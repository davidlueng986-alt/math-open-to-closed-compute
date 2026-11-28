import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace E64Wave9Agent2

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 9 Agent 2 (`wave9_agent2`)

Unconditional, unbounded-order formalization of the Erdős–Gyárfás Conjecture for:
1. **Abelian Normal Intersection Theorem**: Any Cayley graph `Cay(Γ, S)` (`|S| ≥ 3`) where `S`
   meets a normal abelian subgroup `N ◁ Γ` contains a simple `C₄` or `C₈`.
2. **Normal Elementary Abelian 2-Subgroup Lifting Theorem**: For any normal elementary abelian
   2-subgroup `N ◁ Γ`, either `Cay(Γ, S)` contains `C₄` or `C₈`, or every simple `2^k`-cycle in
   `Cay(Γ/N, S̄)` lifts to a simple `2^k`- or `2^(k+1)`-cycle in `Cay(Γ, S)`.
3. **Unconditional Abelian Bi-Cayley Theorem**: For every abelian group `N` (finite or infinite)
   and any 3 distinct elements `t₀, t₁, t₂ ∈ N`, `BiCay(N, {t₀, t₁, t₂})` contains a simple
   `C₄`, `C₈`, or `C₁₆`.
4. **Index-2 Abelian Cayley Theorem**: Every Cayley graph `Cay(Γ, S)` (`|S| ≥ 3`) of any group `Γ`
   having an abelian subgroup of index 2 (including all dihedral `D_{2m}`, generalized dihedral
   `Dih(A)`, and dicyclic `Dic_m` groups) contains a simple `C₄`, `C₈`, or `C₁₆`.
5. **Klein-Bottle-by-ℤ₂ Bipartite Theorem**: Every bipartite 3-involution Cayley graph
   `Cay(Γ, {s₀, s₁, s₂})` satisfying `[s₂, s₀ s₁] = 1` contains a simple `C₄`, `C₈`, or `C₁₆`.
6. **Complete Metabelian 3-Involution Theorem**: Every 3-involution cubic Cayley graph
   `Cay(Γ, {s₀, s₁, s₂})` of EVERY metabelian group `Γ` (finite or infinite, even or odd order)
   contains a simple `C₄`, `C₈`, or `C₁₆`.
7. **Elementary-Abelian-2-by-Metabelian 3-Involution Corollary**: Combining (2) and (6), every
   3-involution cubic Cayley graph of an `(elem-2)-by-metabelian` group satisfies Erdős–Gyárfás.

Zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

/-! ## Section 1: Core Definitions -/

/-- A simple cycle of length `L ≥ 3` in a `SimpleGraph V`. -/
def HasSimpleCycleOfLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V, Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- The Erdős–Gyárfás property: existence of a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycleOfLen G (2 ^ k)

lemma hasPow2Cycle_of_c4 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycleOfLen G 4) :
    HasPow2Cycle G := ⟨2, le_rfl, h⟩

lemma hasPow2Cycle_of_c8 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycleOfLen G 8) :
    HasPow2Cycle G := ⟨3, by omega, h⟩

lemma hasPow2Cycle_of_c16 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycleOfLen G 16) :
    HasPow2Cycle G := ⟨4, by omega, h⟩

lemma hasPow2Cycle_of_c4_c8_c16 {V : Type*} {G : SimpleGraph V}
    (h : HasSimpleCycleOfLen G 4 ∨ HasSimpleCycleOfLen G 8 ∨ HasSimpleCycleOfLen G 16) :
    HasPow2Cycle G := by
  rcases h with h4 | h8 | h16
  · exact hasPow2Cycle_of_c4 h4
  · exact hasPow2Cycle_of_c8 h8
  · exact hasPow2Cycle_of_c16 h16

lemma hasSimpleCycleOfLen_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) {L : ℕ}
    (h : HasSimpleCycleOfLen G L) : HasSimpleCycleOfLen H L := by
  rcases h with ⟨hL, f, hinj, hadj⟩
  exact ⟨hL, f, hinj, fun i => hGH (hadj i)⟩

lemma hasPow2Cycle_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H)
    (h : HasPow2Cycle G) : HasPow2Cycle H := by
  rcases h with ⟨k, hk, hc⟩
  exact ⟨k, hk, hasSimpleCycleOfLen_mono hGH hc⟩

/-- Undirected Cayley graph `Cay(Γ, S)` for a symmetric subset `S ⊆ Γ`. -/
def cayleyGraph (Γ : Type*) [Group Γ] (S : Set Γ) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph Γ where
  Adj x y := x ≠ y ∧ x⁻¹ * y ∈ S
  symm := by
    intro x y ⟨hne, hmem⟩
    refine ⟨hne.symm, ?_⟩
    have hinv : (x⁻¹ * y)⁻¹ ∈ S := hsym _ hmem
    simpa [mul_inv_rev] using hinv
  loopless := fun _ ⟨hne, _⟩ => hne rfl

/-- Bipartite Cayley graph `BiCay(N, T)` on `N × Bool` for an additive abelian group `N`. -/
def biCayleyGraph (N : Type*) [AddCommGroup N] (T : Set N) : SimpleGraph (N × Bool) where
  Adj u v := (u.2 = false ∧ v.2 = true ∧ v.1 - u.1 ∈ T) ∨
             (u.2 = true ∧ v.2 = false ∧ u.1 - v.1 ∈ T)
  symm := by
    intro u v h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩
  loopless := by
    intro u h
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2

/-- A group `Γ` is metabelian if it possesses a normal abelian subgroup `N` containing all
    commutators `a * b * a⁻¹ * b⁻¹`. -/
def IsMetabelian (Γ : Type*) [Group Γ] : Prop :=
  ∃ N : Subgroup Γ, N.Normal ∧
    (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧
    (∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N)

/-! ## Section 2: General Cayley Cycle Helpers -/

lemma cayley_cycle_of_seq {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) {L : ℕ} (hL : 3 ≤ L) (f : Fin L → Γ)
    (hinj : Function.Injective f)
    (hstep : ∀ i : Fin L, (f i)⁻¹ * f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ S) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) L := by
  refine ⟨hL, f, hinj, fun i => ?_⟩
  refine ⟨?_, hstep i⟩
  intro heq
  have hm := hstep i
  rw [heq, inv_mul_cancel] at hm
  exact h1 hm

lemma three_inv_sym {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1) :
    ∀ s ∈ ({s₀, s₁, s₂} : Set Γ), s⁻¹ ∈ ({s₀, s₁, s₂} : Set Γ) := by
  intro s hs
  rcases hs with rfl | rfl | rfl
  · left; exact inv_eq_of_mul_eq_one_right h0
  · right; left; exact inv_eq_of_mul_eq_one_right h1
  · right; right; exact inv_eq_of_mul_eq_one_right h2

lemma cayley_c4_of_comm {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) {x y : Γ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hxyi : y ≠ x⁻¹) (hcomm : x * y = y * x) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 4 := by
  have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
  have hy1 : y ≠ 1 := fun h => h1 (h ▸ hy)
  have hxi : x⁻¹ ∈ S := hsym x hx
  have hyi : y⁻¹ ∈ S := hsym y hy
  let f : Fin 4 → Γ := ![1, x, x * y, y]
  apply cayley_cycle_of_seq h1 (by omega) f
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hij ⊢
    all_goals try rfl
    · exact absurd hij.symm hx1
    · exact absurd (eq_inv_of_mul_eq_one_right hij.symm).symm hxyi
    · exact absurd hij.symm hy1
    · exact absurd hij hx1
    · have : y = 1 := by simpa using congr_arg (x⁻¹ * ·) hij
      exact absurd this.symm hy1
    · exact absurd hij hxy
    · exact absurd (eq_inv_of_mul_eq_one_right hij).symm hxyi
    · have : y = 1 := by simpa using congr_arg (x⁻¹ * ·) hij.symm
      exact absurd this.symm hy1
    · have : x = 1 := by simpa using congr_arg (· * y⁻¹) hij
      exact absurd this hx1
    · exact absurd hij hy1
    · exact absurd hij.symm hxy
    · have : x = 1 := by simpa using congr_arg (· * y⁻¹) hij.symm
      exact absurd this hx1
  · intro i
    fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · simpa using hx
    · simpa using hy
    · have : (x * y)⁻¹ * y = x⁻¹ := by rw [hcomm, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      simpa [this] using hxi
    · simpa using hyi

lemma cayley_c4_of_comm_inv {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) {x y : Γ} (hx : x ∈ S) (hy : y ∈ S)
    (hx2 : x * x = 1) (hy2 : y * y = 1) (hxy : x ≠ y)
    (hcomm : x * y * x * y = 1) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 4 := by
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  have hcomm' : x * y = y * x := by
    have h := congr_arg (· * y) hcomm
    simp only [mul_assoc, hy2, mul_one, one_mul] at h
    have h' := congr_arg (· * x) h
    simp only [mul_assoc, hx2, mul_one] at h'
    exact h'
  exact cayley_c4_of_comm h1 hx hy hxy (by rw [hxi]; exact hxy.symm) hcomm'

/-! ## Section 3: Theorem 1 — Abelian Normal Intersection Theorem -/

/-- **Theorem 1a**: If `a ∈ S ∩ N` and `b ∈ S \ N` for a normal abelian subgroup `N ◁ Γ`, then
    `Cay(Γ, S)` contains a simple `C₄` or `C₈`. -/
theorem abelian_normal_intersection_external_c4_or_c8
    {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) (N : Subgroup Γ) (hN : N.Normal)
    (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    {a b : Γ} (ha : a ∈ S) (haN : a ∈ N) (hb : b ∈ S) (hbN : b ∉ N) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 8 := by
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hai : a⁻¹ ∈ S := hsym a ha
  have hbi : b⁻¹ ∈ S := hsym b hb
  set c : Γ := b * a * b⁻¹ with hc_def
  have hcN : c ∈ N := hN.conj_mem a haN b
  have hc1 : c ≠ 1 := by
    intro h
    have : a = 1 := by
      have := congr_arg (fun z => b⁻¹ * z * b) h
      simp [c, mul_assoc] at this
      exact this
    exact ha1 this
  have hca : c * a = a * c := hNab c hcN a haN
  by_cases hca_eq : c = a
  · left
    have hcomm : b * a = a * b := by
      have := congr_arg (· * b) hca_eq
      simpa [c, mul_assoc] using this
    have hab : b ≠ a := fun h => hbN (h ▸ haN)
    have habi : a ≠ b⁻¹ := fun h => hbN (by
      have : b = a⁻¹ := by rw [← inv_inv b, ← h]
      rw [this]; exact N.inv_mem haN)
    exact cayley_c4_of_comm h1 hb ha hab habi hcomm
  by_cases hcai_eq : c = a⁻¹
  · left
    have hab : b * a = a⁻¹ * b := by
      have := congr_arg (· * b) hcai_eq
      simpa [c, mul_assoc] using this
    let f : Fin 4 → Γ := ![1, b, b * a, a⁻¹]
    apply cayley_cycle_of_seq h1 (by omega) f
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hij ⊢
      all_goals try rfl
      · exact absurd (hij ▸ N.one_mem) hbN
      · exact absurd (by
          have : b = a⁻¹ := by
            have := congr_arg (· * a⁻¹) hij.symm
            simpa [mul_assoc] using this
          rw [this]; exact N.inv_mem haN) hbN
      · exact absurd (inv_eq_one.mp hij.symm) ha1
      · exact absurd (hij.symm ▸ N.one_mem) hbN
      · exact absurd (by simpa using congr_arg (b⁻¹ * ·) hij).symm ha1
      · exact absurd (by
          have : b = a⁻¹ * a⁻¹ := by
            have := congr_arg (· * a⁻¹) hij
            simpa [mul_assoc] using this
          rw [this]; exact N.mul_mem (N.inv_mem haN) (N.inv_mem haN)) hbN
      · exact absurd (by
          have : b = a⁻¹ := by
            have := congr_arg (· * a⁻¹) hij
            simpa [mul_assoc] using this
          rw [this]; exact N.inv_mem haN) hbN
      · exact absurd (by simpa using congr_arg (b⁻¹ * ·) hij.symm).symm ha1
      · exact absurd (by
          have : b = a⁻¹ * a⁻¹ := by
            have := congr_arg (· * a⁻¹) hij.symm
            simpa [mul_assoc] using this
          rw [this]; exact N.mul_mem (N.inv_mem haN) (N.inv_mem haN)) hbN
      · exact absurd (inv_eq_one.mp hij) ha1
      · exact absurd (by
          have : b = a⁻¹ := by
            have := congr_arg (· * a⁻¹) hij.symm
            simpa [mul_assoc] using this
          rw [this]; exact N.inv_mem haN) hbN
      · exact absurd (by
          have : b = a⁻¹ * a⁻¹ := by
            have := congr_arg (· * a⁻¹) hij.symm
            simpa [mul_assoc] using this
          rw [this]; exact N.mul_mem (N.inv_mem haN) (N.inv_mem haN)) hbN
    · intro i
      fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · simpa using hb
      · simpa using ha
      · have : (b * a)⁻¹ * a⁻¹ = b⁻¹ := by
          rw [hab, mul_inv_rev, mul_assoc, inv_inv, inv_mul_cancel, mul_one]
        simpa [this] using hbi
      · simpa using ha
  right
  have hcoset : ∀ x ∈ N, ∀ y ∈ N, x ≠ y * b := by
    intro x hx y hy hxy
    apply hbN
    have : b = y⁻¹ * x := by
      have := congr_arg (y⁻¹ * ·) hxy.symm
      simpa [mul_assoc] using this
    rw [this]; exact N.mul_mem (N.inv_mem hy) hx
  have h_ca_neq1 : c * a ≠ 1 := fun h => hcai_eq (eq_inv_of_mul_eq_one_left h)
  have h_inv_c : b * a⁻¹ * b⁻¹ = c⁻¹ := by simp [c, mul_inv_rev, mul_assoc]
  let f : Fin 8 → Γ := ![1, b, c * b, c, c * a, c * a * b, a * b, a]
  apply cayley_cycle_of_seq h1 (by omega) f
  · intro i j hij
    have h0N : (1 : Γ) ∈ N := N.one_mem
    have h3N : c ∈ N := hcN
    have h4N : c * a ∈ N := N.mul_mem hcN haN
    have h7N : a ∈ N := haN
    have hneq_N : ∀ {x y : Γ}, x ∈ N → y ∈ N → x = y * b → False :=
      fun hx hy h => hcoset x hx y hy h
    have hneq_Nb : ∀ {x y : Γ}, x ∈ N → y ∈ N → x * b = y → False :=
      fun hx hy h => hcoset y hy x hx h.symm
    fin_cases i <;> fin_cases j <;>
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
    all_goals try rfl
    all_goals try (exfalso; exact hneq_N h0N h0N (by simpa using hij))
    all_goals try (exfalso; exact hneq_N h0N h3N hij)
    all_goals try (exfalso; exact hneq_N h0N h4N hij)
    all_goals try (exfalso; exact hneq_N h0N h7N hij)
    all_goals try (exfalso; exact hneq_N h3N h0N (by simpa using hij))
    all_goals try (exfalso; exact hneq_N h3N h3N hij)
    all_goals try (exfalso; exact hneq_N h3N h4N hij)
    all_goals try (exfalso; exact hneq_N h3N h7N hij)
    all_goals try (exfalso; exact hneq_N h4N h0N (by simpa using hij))
    all_goals try (exfalso; exact hneq_N h4N h3N hij)
    all_goals try (exfalso; exact hneq_N h4N h4N hij)
    all_goals try (exfalso; exact hneq_N h4N h7N hij)
    all_goals try (exfalso; exact hneq_N h7N h0N (by simpa using hij))
    all_goals try (exfalso; exact hneq_N h7N h3N hij)
    all_goals try (exfalso; exact hneq_N h7N h4N hij)
    all_goals try (exfalso; exact hneq_N h7N h7N hij)
    all_goals try (exfalso; exact hneq_Nb h0N h0N (by simpa using hij))
    all_goals try (exfalso; exact hneq_Nb h0N h3N (by simpa using hij))
    all_goals try (exfalso; exact hneq_Nb h0N h4N (by simpa using hij))
    all_goals try (exfalso; exact hneq_Nb h0N h7N (by simpa using hij))
    all_goals try (exfalso; exact hneq_Nb h3N h0N hij)
    all_goals try (exfalso; exact hneq_Nb h3N h3N hij)
    all_goals try (exfalso; exact hneq_Nb h3N h4N hij)
    all_goals try (exfalso; exact hneq_Nb h3N h7N hij)
    all_goals try (exfalso; exact hneq_Nb h4N h0N hij)
    all_goals try (exfalso; exact hneq_Nb h4N h3N hij)
    all_goals try (exfalso; exact hneq_Nb h4N h4N hij)
    all_goals try (exfalso; exact hneq_Nb h4N h7N hij)
    all_goals try (exfalso; exact hneq_Nb h7N h0N hij)
    all_goals try (exfalso; exact hneq_Nb h7N h3N hij)
    all_goals try (exfalso; exact hneq_Nb h7N h4N hij)
    all_goals try (exfalso; exact hneq_Nb h7N h7N hij)
    all_goals try exact absurd hij.symm hc1
    all_goals try exact absurd hij hc1
    all_goals try exact absurd hij.symm h_ca_neq1
    all_goals try exact absurd hij h_ca_neq1
    all_goals try exact absurd hij.symm ha1
    all_goals try exact absurd hij ha1
    all_goals try exact absurd hij hca_eq
    all_goals try exact absurd hij.symm hca_eq
    all_goals try (exfalso; apply ha1; simpa using congr_arg (c⁻¹ * ·) hij)
    all_goals try (exfalso; apply ha1; simpa using congr_arg (c⁻¹ * ·) hij.symm)
    all_goals try (exfalso; apply hc1; simpa using congr_arg (· * a⁻¹) hij)
    all_goals try (exfalso; apply hc1; simpa using congr_arg (· * a⁻¹) hij.symm)
    all_goals try (exfalso; apply hc1; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h.symm)
    all_goals try (exfalso; apply hc1; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h)
    all_goals try (exfalso; apply h_ca_neq1; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h.symm)
    all_goals try (exfalso; apply h_ca_neq1; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h)
    all_goals try (exfalso; apply ha1; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h.symm)
    all_goals try (exfalso; apply ha1; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h)
    all_goals try (exfalso; apply hca_eq; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h)
    all_goals try (exfalso; apply hca_eq; have h := congr_arg (· * b⁻¹) hij; simpa [mul_assoc] using h.symm)
    all_goals try (exfalso; apply ha1; have h := congr_arg (fun z => c⁻¹ * z * b⁻¹) hij; simpa [mul_assoc] using h.symm)
    all_goals try (exfalso; apply ha1; have h := congr_arg (fun z => c⁻¹ * z * b⁻¹) hij; simpa [mul_assoc] using h)
    all_goals try (exfalso; apply hc1; have h := congr_arg (fun z => z * b⁻¹ * a⁻¹) hij; simpa [mul_assoc] using h)
    all_goals try (exfalso; apply hc1; have h := congr_arg (fun z => z * b⁻¹ * a⁻¹) hij; simpa [mul_assoc] using h.symm)
  · intro i
    fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · simpa using hb
    · have : b⁻¹ * (c * b) = a := by simp [c, mul_assoc]
      simpa [this] using ha
    · have : (c * b)⁻¹ * c = b⁻¹ := by simp [mul_inv_rev, mul_assoc]
      simpa [this] using hbi
    · simpa using ha
    · simpa [mul_assoc] using hb
    · have : (c * a * b)⁻¹ * (a * b) = a⁻¹ := by
        have hstep : (c * a * b) * a⁻¹ = a * b := by
          calc (c * a * b) * a⁻¹ = c * a * (b * a⁻¹ * b⁻¹) * b := by group
            _ = c * a * c⁻¹ * b := by rw [h_inv_c]
            _ = a * c * c⁻¹ * b := by rw [hca]
            _ = a * b := by group
        exact inv_mul_eq_iff_eq_mul.mpr hstep.symm
      simpa [this] using hai
    · have : (a * b)⁻¹ * a = b⁻¹ := by group
      simpa [this] using hbi
    · simpa using hai

/-- **Theorem 1 (Abelian Normal Intersection Theorem — Full Form)**:
    If `S` contains 3 distinct elements, `1 ∉ S`, `S` is symmetric, `N ◁ Γ` is abelian, and
    `S ∩ N` is nonempty, then `Cay(Γ, S)` contains a simple `C₄` or `C₈`. -/
theorem abelian_normal_intersection_c4_or_c8
    {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) (N : Subgroup Γ) (hN : N.Normal)
    (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    {s₀ s₁ s₂ : Γ} (hs0 : s₀ ∈ S) (hs1 : s₁ ∈ S) (hs2 : s₂ ∈ S)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (hinter : ∃ a ∈ S, a ∈ N) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 8 := by
  rcases hinter with ⟨a, ha, haN⟩
  by_cases h0N : s₀ ∈ N
  · by_cases h1N : s₁ ∈ N
    · by_cases h2N : s₂ ∈ N
      · left
        by_cases h01i : s₁ ≠ s₀⁻¹
        · exact cayley_c4_of_comm h1 hs0 hs1 h01 h01i (hNab s₀ h0N s₁ h1N)
        · push_neg at h01i
          have h02i : s₂ ≠ s₀⁻¹ := fun h => h12 (h01i.trans h.symm)
          exact cayley_c4_of_comm h1 hs0 hs2 h02 h02i (hNab s₀ h0N s₂ h2N)
      · exact abelian_normal_intersection_external_c4_or_c8 h1 N hN hNab ha haN hs2 h2N
    · exact abelian_normal_intersection_external_c4_or_c8 h1 N hN hNab ha haN hs1 h1N
  · exact abelian_normal_intersection_external_c4_or_c8 h1 N hN hNab ha haN hs0 h0N

/-! ## Section 4: Theorem 2 — Normal Elementary Abelian 2-Subgroup Lifting Theorem -/

/-- **Lemma 2.1**: If `N ◁ Γ` has exponent 2 and two distinct `x, y ∈ S` lie in the same coset
    of `N`, then `Cay(Γ, S)` contains `C₄`. -/
theorem normal_elem2_same_coset_c4
    {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) (N : Subgroup Γ) (hN2 : ∀ x ∈ N, x * x = 1)
    {x y : Γ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hcos : x⁻¹ * y ∈ N) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 4 := by
  have hxi : x⁻¹ ∈ S := hsym x hx
  have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
  have hy1 : y ≠ 1 := fun h => h1 (h ▸ hy)
  have hsq : (x⁻¹ * y) * (x⁻¹ * y) = 1 := hN2 _ hcos
  have hlast : x⁻¹ * y * x⁻¹ = y⁻¹ := by
    have := congr_arg (· * y⁻¹) hsq
    simpa [mul_assoc] using this
  let f : Fin 4 → Γ := ![1, x⁻¹, x⁻¹ * y, y⁻¹]
  apply cayley_cycle_of_seq h1 (by omega) f
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hij ⊢
    all_goals try rfl
    · exact absurd (inv_eq_one.mp hij.symm) hx1
    · exact absurd (inv_mul_eq_one.mp hij.symm) hxy
    · exact absurd (inv_eq_one.mp hij.symm) hy1
    · exact absurd (inv_eq_one.mp hij) hx1
    · exact absurd (by simpa using congr_arg (x * ·) hij).symm hy1
    · exact absurd (inv_inj.mp hij) hxy
    · exact absurd (inv_mul_eq_one.mp hij) hxy
    · exact absurd (by simpa using congr_arg (x * ·) hij.symm).symm hy1
    · exact absurd (by
        have h : x⁻¹ * y * y = 1 := by
          have := congr_arg (· * y) hij
          simpa [mul_assoc] using this
        have hx_eq_y2 : x = y * y := by
          have := congr_arg (x * ·) h
          simpa [mul_assoc] using this.symm
        have hyiN : y⁻¹ ∈ N := by
          have : y⁻¹ = x⁻¹ * y := by rw [hx_eq_y2]; group
          rw [this]; exact hcos
        have hyN : y ∈ N := N.inv_mem_iff.mp hyiN
        rw [hN2 y hyN] at hx_eq_y2
        exact hx_eq_y2) hx1
    · exact absurd (inv_eq_one.mp hij) hy1
    · exact absurd (inv_inj.mp hij.symm) hxy
    · exact absurd (by
        have h : x⁻¹ * y * y = 1 := by
          have := congr_arg (· * y) hij.symm
          simpa [mul_assoc] using this
        have hx_eq_y2 : x = y * y := by
          have := congr_arg (x * ·) h
          simpa [mul_assoc] using this.symm
        have hyiN : y⁻¹ ∈ N := by
          have : y⁻¹ = x⁻¹ * y := by rw [hx_eq_y2]; group
          rw [this]; exact hcos
        have hyN : y ∈ N := N.inv_mem_iff.mp hyiN
        rw [hN2 y hyN] at hx_eq_y2
        exact hx_eq_y2) hx1
  · intro i
    fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · simpa using hxi
    · simpa [mul_assoc] using hy
    · have : (x⁻¹ * y)⁻¹ * y⁻¹ = x⁻¹ := by rw [← hlast]; group
      simpa [this] using hxi
    · simpa using hy

/-- **Lemma 2.2 (Elementary Abelian 2-Subgroup Cycle Lifting)**:
    Any simple cycle of length `L ≥ 3` in `Cay(Γ/N, S̄)` lifts to a simple cycle of length
    `L` or `2 * L` in `Cay(Γ, S)`. -/
theorem normal_elem2_lift_cycle
    {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) (N : Subgroup Γ) [N.Normal] (hN2 : ∀ x ∈ N, x * x = 1)
    {L : ℕ} (hL : 3 ≤ L)
    (hsymQ : ∀ s ∈ (QuotientGroup.mk '' S : Set (Γ ⧸ N)),
      s⁻¹ ∈ (QuotientGroup.mk '' S : Set (Γ ⧸ N)))
    (hcyc : HasSimpleCycleOfLen (cayleyGraph (Γ ⧸ N) (QuotientGroup.mk '' S) hsymQ) L) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) L ∨
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) (2 * L) := by
  rcases hcyc with ⟨_, qf, hqinj, hqadj⟩
  have hex : ∀ i : Fin L, ∃ s ∈ S,
      (QuotientGroup.mk s : Γ ⧸ N) = (qf i)⁻¹ * qf ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    rcases (hqadj i).2 with ⟨s, hs, heq⟩
    exact ⟨s, hs, heq⟩
  choose step hstep_mem hstep_q using hex
  let p : ℕ → Γ := Nat.rec 1 (fun k acc => acc * step ⟨k % L, Nat.mod_lt _ (by omega)⟩)
  have hp_succ : ∀ k, p (k + 1) = p k * step ⟨k % L, Nat.mod_lt _ (by omega)⟩ := fun _ => rfl
  have hp_q : ∀ k : ℕ, (QuotientGroup.mk (p k) : Γ ⧸ N) =
      (qf ⟨0, by omega⟩)⁻¹ * qf ⟨k % L, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    induction k with
    | zero => simp [p, Nat.zero_mod]
    | succ k ih =>
      rw [hp_succ, QuotientGroup.mk_mul, ih, hstep_q ⟨k % L, Nat.mod_lt _ (by omega)⟩]
      have hmod : (k % L + 1) % L = (k + 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp only [hmod, mul_assoc, mul_inv_cancel_left]
  set w : Γ := p L with hw_def
  have hwN : w ∈ N := by
    have hqL := hp_q L
    rw [Nat.mod_self] at hqL
    simp only [inv_mul_cancel] at hqL
    exact (QuotientGroup.eq_one_iff w).mp hqL
  have hw2 : w * w = 1 := hN2 w hwN
  have hp_add : ∀ k : ℕ, p (L + k) = w * p k := by
    intro k
    induction k with
    | zero => simp [p, hw_def]
    | succ k ih =>
      rw [← Nat.add_assoc, hp_succ, ih, hp_succ, mul_assoc]
      congr 2
      ext
      simp [Nat.add_mod]
  by_cases hw1 : w = 1
  · left
    let f : Fin L → Γ := fun i => p i.val
    apply cayley_cycle_of_seq h1 hL f
    · intro i j hij
      have hq := congr_arg (QuotientGroup.mk : Γ → Γ ⧸ N) hij
      simp only [f] at hq
      rw [hp_q i.val, hp_q j.val] at hq
      have hfin := hqinj (mul_left_cancel hq)
      have hval := congr_arg Fin.val hfin
      simp only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hval
      exact Fin.ext hval
    · intro i
      simp only [f]
      by_cases hi : i.val + 1 < L
      · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hi
        simp only [hmod, hp_succ, inv_mul_cancel_left]
        have hmi : i.val % L = i.val := Nat.mod_eq_of_lt i.isLt
        simpa [Fin.mk_eq_mk, hmi] using hstep_mem i
      · have hi_eq : i.val + 1 = L := by omega
        have hmod : (i.val + 1) % L = 0 := by rw [hi_eq, Nat.mod_self]
        simp only [hmod, p]
        have hpL : p i.val * step i = 1 := by
          have : p (i.val + 1) = w := by rw [hi_eq]
          rw [hw1, hp_succ] at this
          have hmi : i.val % L = i.val := Nat.mod_eq_of_lt i.isLt
          simpa [hmi] using this
        have : (p i.val)⁻¹ * 1 = step i := by
          rw [mul_one]
          exact inv_eq_of_mul_eq_one_right hpL
        rw [this]
        exact hstep_mem i
  · right
    let f : Fin (2 * L) → Γ := fun i => p i.val
    apply cayley_cycle_of_seq h1 (by omega) f
    · intro i j hij
      have hq := congr_arg (QuotientGroup.mk : Γ → Γ ⧸ N) hij
      simp only [f] at hq
      rw [hp_q i.val, hp_q j.val] at hq
      have hfin := hqinj (mul_left_cancel hq)
      have hmod : i.val % L = j.val % L := congr_arg Fin.val hfin
      by_cases hi : i.val < L
      · by_cases hj : j.val < L
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
          exact Fin.ext hmod
        · have hj_eq : j.val = L + i.val := by omega
          simp only [f, hj_eq, hp_add] at hij
          have : w = 1 := by
            have := congr_arg (· * (p i.val)⁻¹) hij
            simpa [mul_assoc] using this.symm
          exact absurd this hw1
      · by_cases hj : j.val < L
        · have hi_eq : i.val = L + j.val := by omega
          simp only [f, hi_eq, hp_add] at hij
          have : w = 1 := by
            have := congr_arg (· * (p j.val)⁻¹) hij
            simpa [mul_assoc] using this
          exact absurd this hw1
        · have hi_mod : i.val % L = i.val - L := by omega
          have hj_mod : j.val % L = j.val - L := by omega
          rw [hi_mod, hj_mod] at hmod
          exact Fin.ext (by omega)
    · intro i
      simp only [f]
      by_cases hi : i.val + 1 < 2 * L
      · have hmod : (i.val + 1) % (2 * L) = i.val + 1 := Nat.mod_eq_of_lt hi
        simp only [hmod, hp_succ, inv_mul_cancel_left]
        exact hstep_mem ⟨i.val % L, Nat.mod_lt _ (by omega)⟩
      · have hi_eq : i.val + 1 = 2 * L := by omega
        have hmod : (i.val + 1) % (2 * L) = 0 := by rw [hi_eq, Nat.mod_self]
        simp only [hmod, p]
        have hp2L : p (2 * L) = 1 := by
          have : 2 * L = L + L := by omega
          rw [this, hp_add, ← hw_def, hw2]
        have hprod : p i.val * step ⟨i.val % L, Nat.mod_lt _ (by omega)⟩ = 1 := by
          rw [← hp_succ, hi_eq, hp2L]
        have : (p i.val)⁻¹ * 1 = step ⟨i.val % L, Nat.mod_lt _ (by omega)⟩ := by
          rw [mul_one]
          exact inv_eq_of_mul_eq_one_right hprod
        rw [this]
        exact hstep_mem ⟨i.val % L, Nat.mod_lt _ (by omega)⟩

/-- **Theorem 2 (Normal Elementary Abelian 2-Subgroup Erdős–Gyárfás Lifting)**. -/
theorem normal_elem2_eg_lift
    {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) (N : Subgroup Γ) [N.Normal] (hN2 : ∀ x ∈ N, x * x = 1)
    (hsymQ : ∀ s ∈ (QuotientGroup.mk '' S : Set (Γ ⧸ N)),
      s⁻¹ ∈ (QuotientGroup.mk '' S : Set (Γ ⧸ N)))
    (hQ : HasPow2Cycle (cayleyGraph (Γ ⧸ N) (QuotientGroup.mk '' S) hsymQ)) :
    HasPow2Cycle (cayleyGraph Γ S hsym) := by
  rcases hQ with ⟨k, hk, hcyc⟩
  have hL : 3 ≤ 2 ^ k := by
    have : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk)
    omega
  rcases normal_elem2_lift_cycle h1 N hN2 hL hsymQ hcyc with hsame | hdoub
  · exact ⟨k, hk, hsame⟩
  · refine ⟨k + 1, by omega, ?_⟩
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rwa [this]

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
        intro h; apply hne; ext; have := congr_arg Fin.val h; omega
      have hsub : evalAB a b ((ev ⟨i.val / 2, by omega⟩).1 - (ev ⟨j.val / 2, by omega⟩).1,
                              (ev ⟨i.val / 2, by omega⟩).2 - (ev ⟨j.val / 2, by omega⟩).2) = 0 := by
        rw [← evalAB_sub, hij, sub_self]
      exact hforb _ (hinj_ev _ _ hdiv_ne) hsub
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij; cases hij.2
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij; cases hij.2
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq, and_true] at hij
      by_contra hne
      have hdiv_ne : (⟨i.val / 2, by omega⟩ : Fin m) ≠ ⟨j.val / 2, by omega⟩ := by
        intro h; apply hne; ext; have := congr_arg Fin.val h; omega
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
      left; refine ⟨rfl, rfl, ?_⟩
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
          rw [h1, h2, Nat.mod_self, Nat.mod_self]; rfl
      simp only [biCayleyGraph, f, hi, hi1, ↓reduceIte]
      right; refine ⟨rfl, rfl, ?_⟩
      simp only [hdiv]; rw [evalAB_sub]
      rcases hstep_b ⟨i.val / 2, by omega⟩ with h0 | hm | hp
      · exact hmemT _ h0
      · have heq : evalAB a b ((od ⟨i.val / 2, by omega⟩).1 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).1,
                               (od ⟨i.val / 2, by omega⟩).2 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).2) =
                   evalAB a b (((od ⟨i.val / 2, by omega⟩).1 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).1) - rel.1,
                               ((od ⟨i.val / 2, by omega⟩).2 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).2) - rel.2) := by
          rw [← evalAB_sub, hrel, sub_zero]
        rw [heq]; exact hmemT _ hm
      · have heq : evalAB a b ((od ⟨i.val / 2, by omega⟩).1 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).1,
                               (od ⟨i.val / 2, by omega⟩).2 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).2) =
                   evalAB a b (((od ⟨i.val / 2, by omega⟩).1 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).1) + rel.1,
                               ((od ⟨i.val / 2, by omega⟩).2 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).2) + rel.2) := by
          rw [← evalAB_add, hrel, add_zero]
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
      left; refine ⟨rfl, rfl, ?_⟩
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
      right; refine ⟨rfl, rfl, ?_⟩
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
  push_neg at hinter
  have hs0N : s₀ ∉ N := hinter s₀ hs0
  have hs1N : s₁ ∉ N := hinter s₁ hs1
  have hs2N : s₂ ∉ N := hinter s₂ hs2
  have hs0iN : s₀⁻¹ ∉ N := fun h => hs0N (N.inv_mem_iff.mp h)
  letI : CommGroup N :=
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
      refine ⟨fun h => by cases hemb_inj h, ?_⟩
      simp only [emb, Bool.false_eq_true, ↓reduceIte]
      have hmul : (Additive.toMul x).1⁻¹ * ((Additive.toMul y).1 * s₀) =
                  (Additive.toMul (y - x)).1 * s₀ := by
        have : (Additive.toMul (y - x)).1 = (Additive.toMul y).1 * (Additive.toMul x).1⁻¹ := rfl
        rw [this, hNab (Additive.toMul x).1⁻¹ (N.inv_mem (Additive.toMul x).2) (Additive.toMul y).1 (Additive.toMul y).2,
            mul_assoc]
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
      rw [hu, hv]; exact (cayleyGraph Γ S hsym).symm (hstep_fwd v.1 u.1 h3')
  have hpush : ∀ {L : ℕ}, HasSimpleCycleOfLen (biCayleyGraph (Additive N) {0, aN, bN}) L →
      HasSimpleCycleOfLen (cayleyGraph Γ S hsym) L := by
    intro L ⟨hL, f, hinj, hadj⟩
    exact ⟨hL, emb ∘ f, hemb_inj.comp hinj, fun i => hemb_adj _ _ (hadj i)⟩
  rcases abelian_bicayley_zero_c4_c8_c16 ha0 hb0 hab with h4 | h8 | h16
  · exact Or.inl (hpush h4)
  · exact Or.inr (Or.inl (hpush h8))
  · exact Or.inr (Or.inr (hpush h16))

/-! ## Section 6: Theorem 4 — Klein-Bottle-by-ℤ₂ Bipartite Theorem -/

abbrev KleinElem := ℤ × ℤ × Bool

def mulK (u v : KleinElem) : KleinElem :=
  let (i1, j1, e1) := u
  let (i2, j2, e2) := v
  let i2' := if e1 then -i2 else i2
  let j2' := if e1 then -j2 else j2
  let sgn : ℤ := if j1 % 2 = 0 then 1 else -1
  (i1 + sgn * i2', j1 + j2', xor e1 e2)

def invK (u : KleinElem) : KleinElem :=
  let (i, j, e) := u
  let sgn : ℤ := if j % 2 = 0 then 1 else -1
  if e then (sgn * i, j, true) else (-sgn * i, -j, false)

def genK (c : Fin 3) : KleinElem :=
  match c with
  | ⟨0, _⟩ => (0, 0, true)
  | ⟨1, _⟩ => (-1, 0, true)
  | ⟨2, _⟩ => (0, -1, true)

def evalK {Γ : Type*} [Group Γ] (s₀ s₁ s₂ : Γ) (u : KleinElem) : Γ :=
  (s₀ * s₁) ^ u.1 * (s₀ * s₂) ^ u.2.1 * (if u.2.2 then s₀ else 1)

lemma klein_conj_a {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) :
    (s₀ * s₂) * (s₀ * s₁) = (s₀ * s₁)⁻¹ * (s₀ * s₂) := by
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have habi : (s₀ * s₁)⁻¹ = s₁ * s₀ := by rw [mul_inv_rev, hs0i, hs1i]
  rw [habi]
  calc (s₀ * s₂) * (s₀ * s₁) = s₀ * (s₂ * (s₀ * s₁)) := by rw [mul_assoc]
    _ = s₀ * ((s₀ * s₁) * s₂) := by rw [hcomm]
    _ = (s₀ * s₀) * s₁ * s₂ := by simp only [mul_assoc]
    _ = s₁ * s₂ := by rw [h0, one_mul]
    _ = s₁ * (s₀ * s₀) * s₂ := by rw [h0, mul_one]
    _ = (s₁ * s₀) * (s₀ * s₂) := by simp only [mul_assoc]

lemma zpow_conj_inv {Γ : Type*} [Group Γ] {x y : Γ} (h : y * x = x⁻¹ * y) (n : ℤ) :
    y * x ^ n = x ^ (-n) * y := by
  have h1 : y * x * y⁻¹ = x⁻¹ := by rw [h, mul_assoc, mul_inv_cancel, mul_one]
  have hz : y * x ^ n * y⁻¹ = (y * x * y⁻¹) ^ n := (conj_zpow y x n).symm
  rw [h1, inv_zpow, ← zpow_neg] at hz
  have := congr_arg (· * y) hz
  simpa [mul_assoc] using this

lemma klein_zpow_b_a {Γ : Type*} [Group Γ] {a b : Γ} (hba : b * a = a⁻¹ * b) (j i : ℤ) :
    b ^ j * a ^ i = a ^ ((if j % 2 = 0 then (1 : ℤ) else -1) * i) * b ^ j := by
  have hb2 : b ^ (2 : ℤ) * a = a * b ^ (2 : ℤ) := by
    have : b ^ (2 : ℤ) = b * b := by simp [sq]
    rw [this, mul_assoc, hba, ← mul_assoc, zpow_conj_inv hba (-1)]
    simp [mul_assoc]
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := Int.emod_two_eq_zero_or_one j
  have hcomm_even : ∀ k : ℤ, b ^ (2 * k) * a ^ i = a ^ i * b ^ (2 * k) := by
    intro k
    have hcomm2 : Commute (b ^ (2 : ℤ)) a := hb2
    rw [zpow_mul]
    exact (hcomm2.zpow_left k).zpow_right i
  rcases hmod with hm | hm
  · simp only [hm, ↓reduceIte, one_mul]
    have hj : j = 2 * (j / 2) := by omega
    rw [hj]; exact hcomm_even (j / 2)
  · simp only [hm, one_ne_zero, ↓reduceIte, neg_mul, one_mul]
    have hj : j = 2 * (j / 2) + 1 := by omega
    rw [hj, zpow_add, zpow_one, mul_assoc, zpow_conj_inv hba i, ← mul_assoc, hcomm_even (j / 2),
        mul_assoc]

lemma evalK_mul {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) (u v : KleinElem) :
    evalK s₀ s₁ s₂ (mulK u v) = evalK s₀ s₁ s₂ u * evalK s₀ s₁ s₂ v := by
  set a := s₀ * s₁
  set b := s₀ * s₂
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have hs2i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2
  have hs0a : s₀ * a = a⁻¹ * s₀ := by
    simp only [a, mul_inv_rev, hs0i, hs1i, ← mul_assoc, h0, one_mul]
    rw [mul_assoc, h0, mul_one]
  have hs0b : s₀ * b = b⁻¹ * s₀ := by
    simp only [b, mul_inv_rev, hs0i, hs2i, ← mul_assoc, h0, one_mul]
    rw [mul_assoc, h0, mul_one]
  have hba : b * a = a⁻¹ * b := klein_conj_a h0 h1 hcomm
  rcases u with ⟨i1, j1, e1⟩
  rcases v with ⟨i2, j2, e2⟩
  cases e1 <;> cases e2 <;> simp only [evalK, mulK, Bool.false_eq_true, ↓reduceIte,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, mul_one]
  · calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * i2) * b ^ (j1 + j2)
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * i2) * b ^ j1) * b ^ j2 := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ i2) * b ^ j2 := by rw [← klein_zpow_b_a hba j1 i2]
      _ = a ^ i1 * b ^ j1 * (a ^ i2 * b ^ j2) := by simp only [mul_assoc]
  · calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * i2) * b ^ (j1 + j2) * s₀
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * i2) * b ^ j1) * b ^ j2 * s₀ := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ i2) * b ^ j2 * s₀ := by rw [← klein_zpow_b_a hba j1 i2]
      _ = a ^ i1 * b ^ j1 * (a ^ i2 * b ^ j2 * s₀) := by simp only [mul_assoc]
  · have hshift : s₀ * (a ^ i2 * b ^ j2) = a ^ (-i2) * b ^ (-j2) * s₀ := by
      rw [← mul_assoc, zpow_conj_inv hs0a i2, mul_assoc, zpow_conj_inv hs0b j2, ← mul_assoc]
    calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ (j1 + -j2) * s₀
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ j1) * b ^ (-j2) * s₀ := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ (-i2)) * b ^ (-j2) * s₀ := by rw [← klein_zpow_b_a hba j1 (-i2)]
      _ = a ^ i1 * b ^ j1 * (a ^ (-i2) * b ^ (-j2) * s₀) := by simp only [mul_assoc]
      _ = a ^ i1 * b ^ j1 * (s₀ * (a ^ i2 * b ^ j2)) := by rw [← hshift]
      _ = a ^ i1 * b ^ j1 * s₀ * (a ^ i2 * b ^ j2) := by simp only [mul_assoc]
  · have hshift : s₀ * (a ^ i2 * b ^ j2 * s₀) = a ^ (-i2) * b ^ (-j2) := by
      calc s₀ * (a ^ i2 * b ^ j2 * s₀)
          = (s₀ * a ^ i2) * b ^ j2 * s₀ := by simp only [mul_assoc]
        _ = (a ^ (-i2) * s₀) * b ^ j2 * s₀ := by rw [zpow_conj_inv hs0a i2]
        _ = a ^ (-i2) * (s₀ * b ^ j2) * s₀ := by simp only [mul_assoc]
        _ = a ^ (-i2) * (b ^ (-j2) * s₀) * s₀ := by rw [zpow_conj_inv hs0b j2]
        _ = a ^ (-i2) * b ^ (-j2) * (s₀ * s₀) := by simp only [mul_assoc]
        _ = a ^ (-i2) * b ^ (-j2) := by rw [h0, mul_one]
    calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ (j1 + -j2)
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ j1) * b ^ (-j2) := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ (-i2)) * b ^ (-j2) := by rw [← klein_zpow_b_a hba j1 (-i2)]
      _ = a ^ i1 * b ^ j1 * (a ^ (-i2) * b ^ (-j2)) := by simp only [mul_assoc]
      _ = a ^ i1 * b ^ j1 * (s₀ * (a ^ i2 * b ^ j2 * s₀)) := by rw [← hshift]
      _ = a ^ i1 * b ^ j1 * s₀ * (a ^ i2 * b ^ j2 * s₀) := by simp only [mul_assoc]

lemma evalK_inv {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) (u : KleinElem) :
    evalK s₀ s₁ s₂ (invK u) = (evalK s₀ s₁ s₂ u)⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [← evalK_mul h0 h1 h2 hcomm]
  rcases u with ⟨i, j, e⟩
  cases e <;> simp only [invK, mulK, evalK, Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
  · by_cases hj : j % 2 = 0
    · have hj' : (-j) % 2 = 0 := by omega
      simp [hj, hj']
    · have hj' : (-j) % 2 ≠ 0 := by omega
      simp [hj, hj']
  · by_cases hj : j % 2 = 0 <;> simp [hj]

lemma evalK_genK {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1) (c : Fin 3) :
    evalK s₀ s₁ s₂ (genK c) ∈ ({s₀, s₁, s₂} : Set Γ) := by
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have hs2i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2
  fin_cases c
  · left; simp [evalK, genK]
  · right; left; simp [evalK, genK, mul_inv_rev, hs0i, hs1i, mul_assoc, h0]
  · right; right; simp [evalK, genK, mul_inv_rev, hs0i, hs2i, mul_assoc, h0]

def kleinPrefixes (w : List (Fin 3)) : List KleinElem :=
  w.scanl (fun acc c => mulK acc (genK c)) (0, 0, false)

lemma klein_cycle_of_word {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ))
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂)
    (φ : Γ →* ℤˣ) (hφ0 : φ s₀ = -1) (hφ1 : φ s₁ = -1) (hφ2 : φ s₂ = -1)
    (w : List (Fin 3)) (hL : 3 ≤ w.length)
    (hend : evalK s₀ s₁ s₂ ((kleinPrefixes w).getLast (by simp [kleinPrefixes])) = 1)
    (forb : List KleinElem) (hforb : ∀ u ∈ forb, evalK s₀ s₁ s₂ u ≠ 1)
    (hdiff : ∀ i j : Fin w.length, i ≠ j →
      let pi := (kleinPrefixes w)[i.val]'(by simp [kleinPrefixes]; omega)
      let pj := (kleinPrefixes w)[j.val]'(by simp [kleinPrefixes]; omega)
      pi.2.2 = pj.2.2 → mulK (invK pi) pj ∈ forb) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) w.length := by
  have hφ_eval : ∀ u : KleinElem, φ (evalK s₀ s₁ s₂ u) = if u.2.2 then -1 else 1 := by
    intro ⟨i, j, e⟩
    have hφa : φ (s₀ * s₁) = 1 := by rw [map_mul, hφ0, hφ1]; rfl
    have hφb : φ (s₀ * s₂) = 1 := by rw [map_mul, hφ0, hφ2]; rfl
    cases e <;> simp [evalK, map_mul, map_zpow, hφa, hφb, hφ0]
  let f : Fin w.length → Γ := fun i =>
    evalK s₀ s₁ s₂ ((kleinPrefixes w)[i.val]'(by simp [kleinPrefixes]; omega))
  apply cayley_cycle_of_seq h1not hL f
  · intro i j hij
    by_contra hne
    let pi := (kleinPrefixes w)[i.val]'(by simp [kleinPrefixes]; omega)
    let pj := (kleinPrefixes w)[j.val]'(by simp [kleinPrefixes]; omega)
    have hpar : pi.2.2 = pj.2.2 := by
      have hφ := congr_arg φ hij
      simp only [f] at hφ
      rw [hφ_eval pi, hφ_eval pj] at hφ
      cases h1' : pi.2.2 <;> cases h2' : pj.2.2 <;> simp [h1', h2'] at hφ ⊢
    have heval1 : evalK s₀ s₁ s₂ (mulK (invK pi) pj) = 1 := by
      rw [evalK_mul h0 h1 h2 hcomm, evalK_inv h0 h1 h2 hcomm]
      exact inv_mul_eq_one.mpr hij
    exact hforb _ (hdiff i j hne hpar) heval1
  · intro i
    have hscan : ∀ k (hk : k < w.length),
        (kleinPrefixes w)[k + 1]'(by simp [kleinPrefixes]; omega) =
        mulK ((kleinPrefixes w)[k]'(by simp [kleinPrefixes]; omega)) (genK (w[k]'hk)) := by
      intro k hk
      simp [kleinPrefixes, List.getElem_scanl]
    by_cases hi : i.val + 1 < w.length
    · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hi
      simp only [f, hmod]
      rw [hscan i.val i.isLt, evalK_mul h0 h1 h2 hcomm, inv_mul_cancel_left]
      exact evalK_genK h0 h1 h2 (w[i.val]'i.isLt)
    · have hi_eq : i.val + 1 = w.length := by omega
      have hmod : (i.val + 1) % w.length = 0 := by rw [hi_eq, Nat.mod_self]
      simp only [f, hmod]
      have h0elem : (kleinPrefixes w)[0]'(by simp [kleinPrefixes]) = (0, 0, false) := by
        simp [kleinPrefixes]
      have hlast : (kleinPrefixes w)[w.length]'(by simp [kleinPrefixes]) =
                   (kleinPrefixes w).getLast (by simp [kleinPrefixes]) := by
        rw [List.getLast_eq_getElem]; simp [kleinPrefixes]
      have hstep_last : evalK s₀ s₁ s₂ ((kleinPrefixes w)[i.val]'(by simp [kleinPrefixes]; omega)) *
                        evalK s₀ s₁ s₂ (genK (w[i.val]'i.isLt)) = 1 := by
        rw [← evalK_mul h0 h1 h2 hcomm, ← hscan i.val i.isLt]
        simpa [hi_eq, hlast] using hend
      rw [h0elem]
      have heval0 : evalK s₀ s₁ s₂ (0, 0, false) = 1 := by simp [evalK]
      rw [heval0, mul_one, inv_eq_of_mul_eq_one_right hstep_last]
      exact evalK_genK h0 h1 h2 (w[i.val]'i.isLt)

def symKlein (L : List KleinElem) : List KleinElem := L ++ L.map invK

lemma evalK_ne_one_symKlein {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) {L : List KleinElem}
    (h : ∀ u ∈ L, evalK s₀ s₁ s₂ u ≠ 1) : ∀ u ∈ symKlein L, evalK s₀ s₁ s₂ u ≠ 1 := by
  intro u hu
  simp only [symKlein, List.mem_append, List.mem_map] at hu
  rcases hu with h1' | ⟨v, hv, rfl⟩
  · exact h u h1'
  · rw [evalK_inv h0 h1 h2 hcomm]; exact inv_ne_one.mpr (h v hv)

/-- **Theorem 4 (Klein-Bottle-by-ℤ₂ Bipartite Theorem)**. -/
theorem klein_by_z2_bipartite_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂)
    (φ : Γ →* ℤˣ) (hφ0 : φ s₀ = -1) (hφ1 : φ s₁ = -1) (hφ2 : φ s₂ = -1) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  let trivK : List KleinElem := [(1, 0, false), (0, 1, false), (-1, 1, false)]
  have htrivK : ∀ u ∈ trivK, evalK s₀ s₁ s₂ u ≠ 1 := by
    intro u hu
    simp only [trivK, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · simp only [evalK, zpow_one, zpow_zero, Bool.false_eq_true, ↓reduceIte, mul_one]
      intro h; exact h01 (by rw [← hs0i]; exact (eq_inv_of_mul_eq_one_left h).symm)
    · simp only [evalK, zpow_zero, zpow_one, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
      intro h; exact h02 (by rw [← hs0i]; exact (eq_inv_of_mul_eq_one_left h).symm)
    · simp only [evalK, zpow_neg_one, zpow_one, Bool.false_eq_true, ↓reduceIte, mul_one,
        mul_inv_rev, hs0i, hs1i, mul_assoc, h0]
      intro h
      have h' : s₁ * (s₀ * (s₀ * s₂)) = 1 := by simpa [mul_assoc] using h
      rw [← mul_assoc s₀, h0, one_mul] at h'
      exact h12 (by rw [← hs1i]; exact (eq_inv_of_mul_eq_one_left h').symm)
  by_cases hk1 : evalK s₀ s₁ s₂ (-2, 1, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [1, 0, 1, 2] (by decide) hk1 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk2 : evalK s₀ s₁ s₂ (2, 0, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 0, 1] (by decide) hk2 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk3 : evalK s₀ s₁ s₂ (1, 2, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 2, 1, 2] (by decide) hk3 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk4 : evalK s₀ s₁ s₂ (-1, 2, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [1, 2, 0, 2] (by decide) hk4 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk5 : evalK s₀ s₁ s₂ (0, 2, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 2, 0, 2] (by decide) hk5 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk6 : evalK s₀ s₁ s₂ (1, 1, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 0, 2] (by decide) hk6 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  let c4K : List KleinElem :=
    [(-2, 1, false), (2, 0, false), (1, 2, false), (-1, 2, false), (0, 2, false), (1, 1, false)] ++ trivK
  have hc4K : ∀ u ∈ c4K, evalK s₀ s₁ s₂ u ≠ 1 := by
    intro u hu
    simp only [c4K, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with (rfl | rfl | rfl | rfl | rfl | rfl) | ht
    · exact hk1
    · exact hk2
    · exact hk3
    · exact hk4
    · exact hk5
    · exact hk6
    · exact htrivK u ht
  by_cases hk7 : evalK s₀ s₁ s₂ (-3, 1, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [1, 0, 2, 1, 0, 2, 1, 2] (by decide) hk7 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  by_cases hk8 : evalK s₀ s₁ s₂ (3, 0, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 2, 0, 1, 2, 0, 1] (by decide) hk8 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  by_cases hk9 : evalK s₀ s₁ s₂ (2, 2, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 0, 2, 0, 2, 0, 1] (by decide) hk9 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  by_cases hk10 : evalK s₀ s₁ s₂ (2, 1, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 2, 0, 1, 2, 0, 2] (by decide) hk10 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  let c8K : List KleinElem := [(-3, 1, false), (3, 0, false), (2, 2, false), (2, 1, false)] ++ c4K
  have hc8K : ∀ u ∈ c8K, evalK s₀ s₁ s₂ u ≠ 1 := by
    intro u hu
    simp only [c8K, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with (rfl | rfl | rfl | rfl) | h4
    · exact hk7
    · exact hk8
    · exact hk9
    · exact hk10
    · exact hc4K u h4
  right; right
  exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
    [0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 0, 2] (by decide)
    (by simp [kleinPrefixes, mulK, genK, evalK])
    (symKlein c8K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc8K) (by decide)

/-! ## Section 7: Theorem 5 — Complete Metabelian 3-Involution Theorem -/

/-- Helper: If `(s₀ * s₁ * s₂)^2 = 1` for 3 distinct involutions, then `⟨s₀ s₁, s₂ s₀⟩` is an
    abelian subgroup of index ≤ 2 in `⟨s₀, s₁, s₂⟩`, forcing `C₄`, `C₈`, or `C₁₆`. -/
theorem three_involutions_prod_sq_one_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (hsq : (s₀ * s₁ * s₂) * (s₀ * s₁ * s₂) = 1) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  let H : Subgroup Γ := Subgroup.closure {s₀, s₁, s₂}
  let s₀H : H := ⟨s₀, Subgroup.subset_closure (by simp)⟩
  let s₁H : H := ⟨s₁, Subgroup.subset_closure (by simp)⟩
  let s₂H : H := ⟨s₂, Subgroup.subset_closure (by simp)⟩
  have h0H : s₀H * s₀H = 1 := Subtype.ext h0
  have h1H : s₁H * s₁H = 1 := Subtype.ext h1
  have h2H : s₂H * s₂H = 1 := Subtype.ext h2
  have hxy_comm : (s₀ * s₁) * (s₂ * s₀) = (s₂ * s₀) * (s₀ * s₁) := by
    have hmid : s₀ * s₁ * s₂ * s₀ = s₂ * s₁ := by
      calc s₀ * s₁ * s₂ * s₀ = s₀ * s₁ * s₂ * s₀ * (s₁ * s₂ * s₂ * s₁) := by
            simp only [mul_assoc, h2, mul_one, h1]
        _ = (s₀ * s₁ * s₂ * (s₀ * s₁ * s₂)) * (s₂ * s₁) := by simp only [mul_assoc]
        _ = s₂ * s₁ := by rw [hsq, one_mul]
    calc (s₀ * s₁) * (s₂ * s₀) = s₀ * s₁ * s₂ * s₀ := by simp only [mul_assoc]
      _ = s₂ * s₁ := hmid
      _ = s₂ * (s₀ * s₀) * s₁ := by rw [h0, mul_one]
      _ = (s₂ * s₀) * (s₀ * s₁) := by simp only [mul_assoc]
  let xH : H := s₀H * s₁H
  let yH : H := s₂H * s₀H
  let N : Subgroup H := Subgroup.closure {xH, yH}
  have hNab : ∀ u ∈ N, ∀ v ∈ N, u * v = v * u := by
    have hcommH : xH * yH = yH * xH := Subtype.ext hxy_comm
    intro u hu v hv
    refine Subgroup.closure_induction (p := fun u _ => u * v = v * u) ?_ ?_ ?_ ?_ hu
    · intro a ha
      refine Subgroup.closure_induction (p := fun v _ => a * v = v * a) ?_ ?_ ?_ ?_ hv
      · intro b hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact hcommH
        · exact hcommH.symm
        · rfl
      · simp
      · intro b c _ _ hb hc; rw [← mul_assoc, hb, mul_assoc, hc, ← mul_assoc]
      · intro b _ hb
        have := congr_arg (fun z => b⁻¹ * z * b⁻¹) hb
        simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at this
        exact this.symm
    · simp
    · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    · intro a _ ha
      have := congr_arg (fun z => a⁻¹ * z * a⁻¹) ha
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at this
      exact this.symm
  have hs0iH : s₀H⁻¹ = s₀H := inv_eq_of_mul_eq_one_right h0H
  have hs1iH : s₁H⁻¹ = s₁H := inv_eq_of_mul_eq_one_right h1H
  have hs2iH : s₂H⁻¹ = s₂H := inv_eq_of_mul_eq_one_right h2H
  have hs0_conj : ∀ u ∈ N, s₀H * u * s₀H ∈ N := by
    intro u hu
    refine Subgroup.closure_induction (p := fun u _ => s₀H * u * s₀H ∈ N) ?_ ?_ ?_ ?_ hu
    · intro a ha
      rcases ha with rfl | rfl
      · have : s₀H * xH * s₀H = xH⁻¹ := by
          simp only [xH, mul_inv_rev, hs0iH, hs1iH, ← mul_assoc, h0H, one_mul]
        rw [this]; exact N.inv_mem (Subgroup.subset_closure (by simp))
      · have : s₀H * yH * s₀H = yH⁻¹ := by
          simp only [yH, mul_inv_rev, hs0iH, hs2iH, mul_assoc, h0H, mul_one]
        rw [this]; exact N.inv_mem (Subgroup.subset_closure (by simp))
    · simp [h0H, N.one_mem]
    · intro a b _ _ ha hb
      have : s₀H * (a * b) * s₀H = (s₀H * a * s₀H) * (s₀H * b * s₀H) := by
        simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul]
      rw [this]; exact N.mul_mem ha hb
    · intro a _ ha
      have : s₀H * a⁻¹ * s₀H = (s₀H * a * s₀H)⁻¹ := by simp only [mul_inv_rev, hs0iH, mul_assoc]
      rw [this]; exact N.inv_mem ha
  have hcover : ∀ g : H, g ∈ N ∨ s₀H * g ∈ N := by
    intro ⟨g, hg⟩
    refine Subgroup.closure_induction (p := fun g hg => (⟨g, hg⟩ : H) ∈ N ∨ s₀H * ⟨g, hg⟩ ∈ N)
      ?_ ?_ ?_ ?_ hg
    · intro a ha
      rcases ha with rfl | rfl | rfl
      · right; have : s₀H * s₀H = 1 := h0H; rw [this]; exact N.one_mem
      · right; exact Subgroup.subset_closure (by simp [xH])
      · right
        have : s₀H * s₂H = yH⁻¹ := by simp [yH, mul_inv_rev, hs0iH, hs2iH]
        rw [this]; exact N.inv_mem (Subgroup.subset_closure (by simp))
    · left; exact N.one_mem
    · intro a b ha hb iha ihb
      rcases iha with haN | haN <;> rcases ihb with hbN | hbN
      · left; exact N.mul_mem haN hbN
      · right
        have : s₀H * (⟨a, ha⟩ * ⟨b, hb⟩) = (s₀H * ⟨a, ha⟩ * s₀H) * (s₀H * ⟨b, hb⟩) := by
          simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul]
        rw [this]; exact N.mul_mem (hs0_conj _ haN) hbN
      · right; rw [← mul_assoc]; exact N.mul_mem haN hbN
      · left
        have : (⟨a, ha⟩ : H) * ⟨b, hb⟩ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H) * (s₀H * ⟨b, hb⟩) := by
          simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
        rw [this]; exact N.mul_mem (hs0_conj _ haN) hbN
    · intro a ha iha
      rcases iha with haN | haN
      · left; exact N.inv_mem haN
      · right
        have : s₀H * (⟨a, ha⟩ : H)⁻¹ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H)⁻¹ := by
          simp only [mul_inv_rev, hs0iH, mul_assoc, h0H, mul_one]
        rw [this]; exact N.inv_mem (hs0_conj _ haN)
  have hidx2 : ∀ u v : H, u ∉ N → v ∉ N → u * v ∈ N := by
    intro u v hu hv
    have hu' : s₀H * u ∈ N := (hcover u).resolve_left hu
    have hv' : s₀H * v ∈ N := (hcover v).resolve_left hv
    have : u * v = (s₀H * (s₀H * u) * s₀H) * (s₀H * v) := by
      simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
    rw [this]; exact N.mul_mem (hs0_conj _ hu') hv'
  have h1notH : (1 : H) ∉ ({s₀H, s₁H, s₂H} : Set H) := by
    rintro (h | h | h)
    · exact h0ne1 (congr_arg Subtype.val h).symm
    · exact h1ne1 (congr_arg Subtype.val h).symm
    · exact h2ne1 (congr_arg Subtype.val h).symm
  have hresH := index2_abelian_cayley_c4_c8_c16 (hsym := three_inv_sym h0H h1H h2H)
    h1notH N hNab hidx2 (by simp) (by simp) (by simp)
    (fun h => h01 (congr_arg Subtype.val h))
    (fun h => h02 (congr_arg Subtype.val h))
    (fun h => h12 (congr_arg Subtype.val h))
  have hpush : ∀ {L : ℕ},
      HasSimpleCycleOfLen (cayleyGraph H {s₀H, s₁H, s₂H} (three_inv_sym h0H h1H h2H)) L →
      HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) L := by
    intro L ⟨hL, f, hinj, hadj⟩
    refine ⟨hL, Subtype.val ∘ f, Subtype.val_injective.comp hinj, fun i => ?_⟩
    rcases hadj i with ⟨hne, hmem⟩
    refine ⟨fun h => hne (Subtype.val_injective h), ?_⟩
    rcases hmem with h | h | h
    · left; exact congr_arg Subtype.val h
    · right; left; exact congr_arg Subtype.val h
    · right; right; exact congr_arg Subtype.val h
  rcases hresH with h4 | h8 | h16
  · exact Or.inl (hpush h4)
  · exact Or.inr (Or.inl (hpush h8))
  · exact Or.inr (Or.inr (hpush h16))

def evalW {Γ : Type*} [Group Γ] (s₀ s₁ s₂ : Γ) : List (Fin 3) → Γ
  | [] => 1
  | c :: cs => (match c with | ⟨0, _⟩ => s₀ | ⟨1, _⟩ => s₁ | ⟨2, _⟩ => s₂) * evalW s₀ s₁ s₂ cs

lemma evalW_append {Γ : Type*} [Group Γ] (s₀ s₁ s₂ : Γ) (u v : List (Fin 3)) :
    evalW s₀ s₁ s₂ (u ++ v) = evalW s₀ s₁ s₂ u * evalW s₀ s₁ s₂ v := by
  induction u with
  | nil => simp [evalW]
  | cons c cs ih => simp [evalW, ih, mul_assoc]

def wordParity : List (Fin 3) → Bool × Bool × Bool
  | [] => (false, false, false)
  | c :: cs =>
    let (p0, p1, p2) := wordParity cs
    match c with
    | ⟨0, _⟩ => (!p0, p1, p2)
    | ⟨1, _⟩ => (p0, !p1, p2)
    | ⟨2, _⟩ => (p0, p1, !p2)

lemma mk_evalW_eq_parity {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (N : Subgroup Γ) [N.Normal] (hNcomm : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N)
    (w : List (Fin 3)) :
    (QuotientGroup.mk (evalW s₀ s₁ s₂ w) : Γ ⧸ N) =
      (if (wordParity w).1 then QuotientGroup.mk s₀ else 1) *
      (if (wordParity w).2.1 then QuotientGroup.mk s₁ else 1) *
      (if (wordParity w).2.2 then QuotientGroup.mk s₂ else 1) := by
  have hqcomm : ∀ x y : Γ ⧸ N, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    have hc : (QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) : Γ ⧸ N) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hNcomm a b)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hc
    have h1' := congr_arg (· * (QuotientGroup.mk b : Γ ⧸ N)) hc
    simp only [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h1'
    have h2' := congr_arg (· * (QuotientGroup.mk a : Γ ⧸ N)) h1'
    simp only [mul_assoc, inv_mul_cancel, mul_one] at h2'
    exact h2'
  have hq0 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₀ = 1 := by
    rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
  have hq1 : (QuotientGroup.mk s₁ : Γ ⧸ N) * QuotientGroup.mk s₁ = 1 := by
    rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
  have hq2 : (QuotientGroup.mk s₂ : Γ ⧸ N) * QuotientGroup.mk s₂ = 1 := by
    rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  induction w with
  | nil => simp [evalW, wordParity]
  | cons c cs ih =>
    rcases hwp : wordParity cs with ⟨p0, p1, p2⟩
    rw [hwp] at ih
    fin_cases c <;> simp only [evalW, wordParity, hwp, QuotientGroup.mk_mul, ih]
    · cases p0 <;> simp [hq0, ← mul_assoc]
    · cases p1
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [← mul_assoc, hqcomm (QuotientGroup.mk s₁), mul_assoc]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
        calc QuotientGroup.mk s₁ * ((if p0 then QuotientGroup.mk s₀ else 1) * QuotientGroup.mk s₁ *
              (if p2 then QuotientGroup.mk s₂ else 1))
            = (if p0 then QuotientGroup.mk s₀ else 1) * (QuotientGroup.mk s₁ * QuotientGroup.mk s₁) *
              (if p2 then QuotientGroup.mk s₂ else 1) := by
              rw [← mul_assoc, ← mul_assoc, hqcomm (QuotientGroup.mk s₁) (if p0 then _ else 1),
                  mul_assoc, mul_assoc]
          _ = (if p0 then QuotientGroup.mk s₀ else 1) * (if p2 then QuotientGroup.mk s₂ else 1) := by
              rw [hq1, mul_one]
    · cases p2
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [hqcomm (QuotientGroup.mk s₂)]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [hqcomm (QuotientGroup.mk s₂), mul_assoc, hq2, mul_one]

lemma cayley_cycle_of_word {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ))
    (w : List (Fin 3)) (hL : 3 ≤ w.length)
    (hend : evalW s₀ s₁ s₂ w = 1)
    (hinj : ∀ i j : Fin w.length, i < j → evalW s₀ s₁ s₂ (w.drop i.val |>.take (j.val - i.val)) ≠ 1) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) w.length := by
  let f : Fin w.length → Γ := fun i => evalW s₀ s₁ s₂ (w.take i.val)
  apply cayley_cycle_of_seq h1not hL f
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : w.take j.val = w.take i.val ++ (w.drop i.val).take (j.val - i.val) := by
        rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      simp only [f] at hij
      rw [htake, evalW_append] at hij
      have h1' : evalW s₀ s₁ s₂ ((w.drop i.val).take (j.val - i.val)) = 1 := by
        simpa using (mul_left_cancel (by simpa [mul_one] using hij)).symm
      exact hinj i j hlt h1'
    · have htake : w.take i.val = w.take j.val ++ (w.drop j.val).take (i.val - j.val) := by
        rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hgt)]
      simp only [f] at hij
      rw [htake, evalW_append] at hij
      have h1' : evalW s₀ s₁ s₂ ((w.drop j.val).take (i.val - j.val)) = 1 := by
        simpa using (mul_left_cancel (by simpa [mul_one] using hij.symm)).symm
      exact hinj j i hgt h1'
  · intro i
    have hgen : ∀ c : Fin 3,
        (match c with | ⟨0, _⟩ => s₀ | ⟨1, _⟩ => s₁ | ⟨2, _⟩ => s₂) ∈ ({s₀, s₁, s₂} : Set Γ) := by
      intro c; fin_cases c <;> simp
    by_cases hi : i.val + 1 < w.length
    · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hi
      have htake : w.take (i.val + 1) = w.take i.val ++ [w[i.val]'i.isLt] := List.take_succ_eq_append_getElem i.isLt
      simp only [f, hmod, htake, evalW_append, inv_mul_cancel_left]
      simpa [evalW] using hgen (w[i.val]'i.isLt)
    · have hi_eq : i.val + 1 = w.length := by omega
      have hmod : (i.val + 1) % w.length = 0 := by rw [hi_eq, Nat.mod_self]
      have htake : w = w.take i.val ++ [w[i.val]'i.isLt] := by
        have := List.take_succ_eq_append_getElem i.isLt
        rw [hi_eq, List.take_length] at this; exact this
      have hprod : evalW s₀ s₁ s₂ (w.take i.val) *
                   (match w[i.val]'i.isLt with | ⟨0, _⟩ => s₀ | ⟨1, _⟩ => s₁ | ⟨2, _⟩ => s₂) = 1 := by
        have := congr_arg (evalW s₀ s₁ s₂) htake
        rw [hend, evalW_append] at this
        simpa [evalW] using this.symm
      simp only [f, hmod, List.take_zero, evalW, mul_one]
      rw [inv_eq_of_mul_eq_one_right hprod]
      exact hgen (w[i.val]'i.isLt)

lemma evalW_ne_one_of_mk_ne_one {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (N : Subgroup Γ) [N.Normal] (u : List (Fin 3))
    (h : (QuotientGroup.mk (evalW s₀ s₁ s₂ u) : Γ ⧸ N) ≠ 1) :
    evalW s₀ s₁ s₂ u ≠ 1 := fun h1 => h (by rw [h1, QuotientGroup.mk_one])

/-- **Subcase 4b**: `s₀ * s₁ * s₂ ∈ N`, with `s₀, s₁, s₂ ∉ N` -> `C₄, C₈,` or `C₁₆`. -/
theorem metabelian_subcase4b_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (N : Subgroup Γ) [N.Normal]
    (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hNcomm : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N)
    (hs0N : s₀ ∉ N) (hs1N : s₁ ∉ N) (hs2N : s₂ ∉ N)
    (h012N : s₀ * s₁ * s₂ ∈ N) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have hs2i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2
  by_cases hc01 : s₀ * s₁ * s₀ * s₁ = 1
  · exact Or.inl (cayley_c4_of_comm_inv h1not (by simp) (by simp) h0 h1 h01 hc01)
  by_cases hc02 : s₀ * s₂ * s₀ * s₂ = 1
  · exact Or.inl (cayley_c4_of_comm_inv h1not (by simp) (by simp) h0 h2 h02 hc02)
  by_cases ht102 : s₁ * s₀ * s₂ = 1
  · left
    have hs10 : s₁ * s₀ = s₂ := by
      have := congr_arg (· * s₂) ht102; simpa [mul_assoc, h2] using this
    have hc : s₁ * s₀ * s₁ * s₀ = 1 := by rw [mul_assoc, ← mul_assoc s₁ s₀, hs10, hs10, h2]
    exact cayley_c4_of_comm_inv h1not (by simp) (by simp) h1 h0 h01.symm hc
  have hq0ne : (QuotientGroup.mk s₀ : Γ ⧸ N) ≠ 1 := fun h => hs0N ((QuotientGroup.eq_one_iff _).mp h)
  have hq1ne : (QuotientGroup.mk s₁ : Γ ⧸ N) ≠ 1 := fun h => hs1N ((QuotientGroup.eq_one_iff _).mp h)
  have hq2ne : (QuotientGroup.mk s₂ : Γ ⧸ N) ≠ 1 := fun h => hs2N ((QuotientGroup.eq_one_iff _).mp h)
  have hq012 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ * QuotientGroup.mk s₂ = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact (QuotientGroup.eq_one_iff _).mpr h012N
  have hq0 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₀ = 1 := by
    rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
  have hq2 : (QuotientGroup.mk s₂ : Γ ⧸ N) * QuotientGroup.mk s₂ = 1 := by
    rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  have hpar_ne1 : ∀ u : List (Fin 3),
      wordParity u ≠ (false, false, false) → wordParity u ≠ (true, true, true) →
      evalW s₀ s₁ s₂ u ≠ 1 := by
    intro u hp0 hp1
    apply evalW_ne_one_of_mk_ne_one N u
    rw [mk_evalW_eq_parity h0 h1 h2 N hNcomm u]
    rcases hwp : wordParity u with ⟨a, b, c⟩
    rw [hwp] at hp0 hp1
    cases a <;> cases b <;> cases c
    · exact absurd rfl hp0
    · simpa using hq2ne
    · simpa using hq1ne
    · intro h
      have : (QuotientGroup.mk s₀ : Γ ⧸ N) = 1 := by
        have := congr_arg (QuotientGroup.mk s₀ * ·) h
        simpa [← mul_assoc, hq012] using this
      exact hq0ne this
    · simpa using hq0ne
    · intro h
      have : (QuotientGroup.mk s₁ : Γ ⧸ N) = 1 := by
        have h' : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₂ = 1 := by simpa using h
        have hq01 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ = QuotientGroup.mk s₂ := by
          have := congr_arg (· * QuotientGroup.mk s₂) hq012
          simpa [mul_assoc, hq2] using this
        have := congr_arg (QuotientGroup.mk s₀ * ·) hq01
        simp only [← mul_assoc, hq0, one_mul] at this
        exact this.trans h'
      exact hq1ne this
    · intro h
      have : (QuotientGroup.mk s₂ : Γ ⧸ N) = 1 := by
        have h' : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ = 1 := by simpa using h
        simpa [h'] using hq012
      exact hq2ne this
    · exact absurd rfl hp1
  have h_not_201 : s₂ * s₀ * s₁ ≠ 1 := fun h => ht102 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have h_not_01020 : s₀ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => ht102 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have h_not_02010 : s₀ * s₂ * s₀ * s₁ * s₀ ≠ 1 := fun h => h_not_201 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have h_not_1010 : s₁ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc01 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, mul_assoc] using this)
  have h_not_2020 : s₂ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc02 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs2i, mul_assoc] using this)
  have h_not_1010201 : s₁ * s₀ * s₁ * s₀ * s₂ * s₀ * s₁ ≠ 1 := fun h => h_not_01020 (by
    have := congr_arg (fun z => s₁ * z * s₁) h
    simp only [mul_assoc, h1, mul_one, one_mul] at this
    rw [← mul_assoc s₁ s₁, h1, one_mul] at this; exact this)
  have h_not_2010202 : s₂ * s₀ * s₁ * s₀ * s₂ * s₀ * s₂ ≠ 1 := fun h => h_not_01020 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  have h_not_1020101 : s₁ * s₀ * s₂ * s₀ * s₁ * s₀ * s₁ ≠ 1 := fun h => h_not_02010 (by
    have := congr_arg (fun z => s₁ * z * s₁) h
    simp only [mul_assoc, h1, mul_one, one_mul] at this
    rw [← mul_assoc s₁ s₁, h1, one_mul] at this; exact this)
  have h_not_2020102 : s₂ * s₀ * s₂ * s₀ * s₁ * s₀ * s₂ ≠ 1 := fun h => h_not_02010 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  by_cases hc8a : evalW s₀ s₁ s₂ [0, 1, 0, 2, 0, 1, 0, 2] = 1
  · right; left
    apply cayley_cycle_of_word h0 h1 h2 h1not [0, 1, 0, 2, 0, 1, 0, 2] (by decide) hc8a
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; omega)
    all_goals first
      | (apply hpar_ne1; decide; decide)
      | (simpa [evalW, mul_assoc] using ht102)
      | (simpa [evalW, mul_assoc] using h_not_201)
      | (simpa [evalW, mul_assoc] using h_not_01020)
      | (simpa [evalW, mul_assoc] using h_not_02010)
  by_cases hc8b : evalW s₀ s₁ s₂ [0, 1, 0, 2, 0, 2, 0, 1] = 1
  · right; left
    apply cayley_cycle_of_word h0 h1 h2 h1not [0, 1, 0, 2, 0, 2, 0, 1] (by decide) hc8b
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; omega)
    all_goals first
      | (apply hpar_ne1; decide; decide)
      | (simpa [evalW, mul_assoc] using hc01)
      | (simpa [evalW, mul_assoc] using hc02)
      | (simpa [evalW, mul_assoc] using h_not_1010)
      | (simpa [evalW, mul_assoc] using h_not_2020)
      | (simpa [evalW, mul_assoc] using ht102)
      | (simpa [evalW, mul_assoc] using h_not_201)
      | (simpa [evalW, mul_assoc] using h_not_01020)
      | (simpa [evalW, mul_assoc] using h_not_02010)
  have h_comm02 : s₀ * s₂ * s₀ * s₂ ∈ N := by have := hNcomm s₀ s₂; rwa [hs0i, hs2i] at this
  have h_201N : s₂ * s₀ * s₁ ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ h012N s₂
    simpa [hs2i, mul_assoc, h2] using this
  have h_102N : s₁ * s₀ * s₂ ∈ N := by
    have : (s₂ * s₀ * s₁)⁻¹ = s₁ * s₀ * s₂ := by simp [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc]
    rw [← this]; exact N.inv_mem h_201N
  have h_02010N : s₀ * s₂ * s₀ * s₁ * s₀ ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ h_201N s₀
    simpa [hs0i, mul_assoc] using this
  have h_2020N : s₂ * s₀ * s₂ * s₀ ∈ N := by
    have : (s₀ * s₂ * s₀ * s₂)⁻¹ = s₂ * s₀ * s₂ * s₀ := by simp [mul_inv_rev, hs0i, hs2i, mul_assoc]
    rw [← this]; exact N.inv_mem h_comm02
  have hw16_eq1 : evalW s₀ s₁ s₂ [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] = 1 := by
    set A := s₀ * s₁ * s₀ * s₁
    set B := s₀ * s₂ * s₀ * s₁ * s₀
    set C := s₂ * s₀ * s₂ * s₀
    set D := s₁ * s₀ * s₂
    have hBC : B * C = C * B := hNab B h_02010N C h_2020N
    have hBD : B * D = D * B := hNab B h_02010N D h_102N
    have hCD : C * D = D * C := hNab C h_2020N D h_102N
    have hAD : A * D = s₀ * s₁ * s₂ := by
      simp only [A, D, mul_assoc]
      rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₀ s₀, h0, one_mul]
    have hCB : C * B = s₂ * s₁ * s₀ := by
      simp only [C, B, mul_assoc]
      rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₂ s₂, h2, one_mul, ← mul_assoc s₀ s₀, h0, one_mul]
    have hprod : A * B * C * D = 1 := by
      calc A * B * C * D = A * (B * C) * D := by simp only [mul_assoc]
        _ = A * (C * B) * D := by rw [hBC]
        _ = A * C * (B * D) := by simp only [mul_assoc]
        _ = A * C * (D * B) := by rw [hBD]
        _ = A * (C * D) * B := by simp only [mul_assoc]
        _ = A * (D * C) * B := by rw [hCD]
        _ = (A * D) * (C * B) := by simp only [mul_assoc]
        _ = (s₀ * s₁ * s₂) * (s₂ * s₁ * s₀) := by rw [hAD, hCB]
        _ = 1 := by
          simp only [mul_assoc]
          rw [← mul_assoc s₂ s₂, h2, one_mul, ← mul_assoc s₁ s₁, h1, one_mul, h0]
    simpa [evalW, A, B, C, D, mul_assoc] using hprod
  have hcomp_ne1 : ∀ (i j : Fin 16), i < j →
      evalW s₀ s₁ s₂ (([0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] : List (Fin 3)).drop j.val ++
                      ([0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] : List (Fin 3)).take i.val) ≠ 1 →
      evalW s₀ s₁ s₂ ((([0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] : List (Fin 3)).drop i.val).take (j.val - i.val)) ≠ 1 := by
    intro i j hlt hcomp hsub
    let w : List (Fin 3) := [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2]
    have hsplit : w = w.take i.val ++ (w.drop i.val).take (j.val - i.val) ++ w.drop j.val := by
      rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hlt), List.take_append_drop]
    have h1' : evalW s₀ s₁ s₂ (w.take i.val) * evalW s₀ s₁ s₂ (w.drop j.val) = 1 := by
      have := congr_arg (evalW s₀ s₁ s₂) hsplit
      rw [hw16_eq1, evalW_append, evalW_append, hsub, mul_one] at this
      exact this.symm
    have h2' : evalW s₀ s₁ s₂ (w.drop j.val ++ w.take i.val) = 1 := by
      rw [evalW_append]
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right h1')
    exact hcomp h2'
  have hc8a' : s₀ * s₁ * s₀ * s₂ * s₀ * s₁ * s₀ * s₂ ≠ 1 := by simpa [evalW, mul_assoc] using hc8a
  have hc8a_rot : s₁ * s₀ * s₂ * s₀ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc8a' (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  have hc8a_inv : s₂ * s₀ * s₁ * s₀ * s₂ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc8a' (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have hc8a_rot2 : s₀ * s₂ * s₀ * s₁ * s₀ * s₂ * s₀ * s₁ ≠ 1 := fun h => hc8a_inv (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b' : s₀ * s₁ * s₀ * s₂ * s₀ * s₂ * s₀ * s₁ ≠ 1 := by simpa [evalW, mul_assoc] using hc8b
  have hc8b_rot : s₁ * s₀ * s₂ * s₀ * s₂ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc8b' (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  have hc8b_inv : s₁ * s₀ * s₁ * s₀ * s₂ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc8b' (by
    have := congr_arg (fun z => s₁ * s₀ * z * s₀ * s₁) h
    simp only [mul_assoc, h0, h1, mul_one, one_mul] at this
    rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b_rot2 : s₀ * s₁ * s₀ * s₁ * s₀ * s₂ * s₀ * s₂ ≠ 1 := fun h => hc8b_inv (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b_rot3 : s₀ * s₂ * s₀ * s₂ * s₀ * s₁ * s₀ * s₁ ≠ 1 := fun h => hc8b_rot2 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have hc8b_rot4 : s₂ * s₀ * s₂ * s₀ * s₁ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc8b_rot3 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  have hc8b_rot5 : s₀ * s₂ * s₀ * s₁ * s₀ * s₁ * s₀ * s₂ ≠ 1 := fun h => hc8b_rot3 (by
    have := congr_arg (fun z => s₀ * s₂ * z * s₂ * s₀) h
    simp only [mul_assoc, h0, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul, ← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b_rot6 : s₂ * s₀ * s₁ * s₀ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc8b_rot5 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  right; right
  apply cayley_cycle_of_word h0 h1 h2 h1not [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2]
    (by decide) hw16_eq1
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; omega)
  all_goals first
    | (apply hpar_ne1; decide; decide)
    | (simpa [evalW, mul_assoc] using hc01)
    | (simpa [evalW, mul_assoc] using hc02)
    | (simpa [evalW, mul_assoc] using h_not_1010)
    | (simpa [evalW, mul_assoc] using h_not_2020)
    | (simpa [evalW, mul_assoc] using ht102)
    | (simpa [evalW, mul_assoc] using h_not_201)
    | (simpa [evalW, mul_assoc] using h_not_01020)
    | (simpa [evalW, mul_assoc] using h_not_02010)
    | (simpa [evalW, mul_assoc] using h_not_1010201)
    | (simpa [evalW, mul_assoc] using h_not_2010202)
    | (simpa [evalW, mul_assoc] using h_not_1020101)
    | (simpa [evalW, mul_assoc] using h_not_2020102)
    | (simpa [evalW, mul_assoc] using hc8a')
    | (simpa [evalW, mul_assoc] using hc8a_rot)
    | (simpa [evalW, mul_assoc] using hc8a_inv)
    | (simpa [evalW, mul_assoc] using hc8a_rot2)
    | (simpa [evalW, mul_assoc] using hc8b')
    | (simpa [evalW, mul_assoc] using hc8b_rot)
    | (simpa [evalW, mul_assoc] using hc8b_inv)
    | (simpa [evalW, mul_assoc] using hc8b_rot2)
    | (simpa [evalW, mul_assoc] using hc8b_rot3)
    | (simpa [evalW, mul_assoc] using hc8b_rot4)
    | (simpa [evalW, mul_assoc] using hc8b_rot5)
    | (simpa [evalW, mul_assoc] using hc8b_rot6)
    | (apply hcomp_ne1 _ _ hij; first
        | (simpa [evalW, mul_assoc] using hc01)
        | (simpa [evalW, mul_assoc] using hc02)
        | (simpa [evalW, mul_assoc] using h_not_1010)
        | (simpa [evalW, mul_assoc] using h_not_2020)
        | (simpa [evalW, mul_assoc] using ht102)
        | (simpa [evalW, mul_assoc] using h_not_201)
        | (simpa [evalW, mul_assoc] using h_not_01020)
        | (simpa [evalW, mul_assoc] using h_not_02010)
        | (simpa [evalW, mul_assoc] using h_not_1010201)
        | (simpa [evalW, mul_assoc] using h_not_2010202)
        | (simpa [evalW, mul_assoc] using h_not_1020101)
        | (simpa [evalW, mul_assoc] using h_not_2020102))

/-- **Bipartite Metabelian Main Case** (covers BOTH full `ℤ₂³` AND Subcase 4a `s₀ s₁ ∈ N`). -/
theorem metabelian_bipartite_main_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (N : Subgroup Γ) [N.Normal]
    (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hNcomm : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N)
    (hs0N : s₀ ∉ N) (hs1N : s₁ ∉ N) (hs2N : s₂ ∉ N)
    (h02N : s₀ * s₂ ∉ N) (h12N : s₁ * s₂ ∉ N) (h012N : s₀ * s₁ * s₂ ∉ N) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have hs2i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2
  by_cases hc01 : s₀ * s₁ * s₀ * s₁ = 1
  · exact Or.inl (cayley_c4_of_comm_inv h1not (by simp) (by simp) h0 h1 h01 hc01)
  by_cases hsq012 : (s₀ * s₁ * s₂) * (s₀ * s₁ * s₂) = 1
  · exact three_involutions_prod_sq_one_c4_c8_c16 h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12 hsq012
  by_cases hklein : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂
  · let H : Subgroup Γ := Subgroup.closure {s₀, s₁, s₂}
    let s₀H : H := ⟨s₀, Subgroup.subset_closure (by simp)⟩
    let s₁H : H := ⟨s₁, Subgroup.subset_closure (by simp)⟩
    let s₂H : H := ⟨s₂, Subgroup.subset_closure (by simp)⟩
    have h0H : s₀H * s₀H = 1 := Subtype.ext h0
    have h1H : s₁H * s₁H = 1 := Subtype.ext h1
    have h2H : s₂H * s₂H = 1 := Subtype.ext h2
    have hq_not_even : ∀ x : Γ,
        (x = s₀ ∨ x = s₁ ∨ x = s₂) →
        x ∉ N ∧ s₀ * s₁ * x ∉ N ∧ s₀ * s₂ * x ∉ N ∧ s₁ * s₂ * x ∉ N := by
      have hqcomm : ∀ a b : Γ, a * b ∈ N ↔ b * a ∈ N := by
        intro a b
        have hc : a * b * a⁻¹ * b⁻¹ ∈ N := hNcomm a b
        constructor <;> intro h
        · have : b * a = (a * b * a⁻¹ * b⁻¹)⁻¹ * (a * b) := by group
          rw [this]; exact N.mul_mem (N.inv_mem hc) h
        · have : a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          rw [this]; exact N.mul_mem hc h
      intro x hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨hs0N, ?_, ?_, ?_⟩
        · intro h; apply hs1N; have := (hqcomm (s₀ * s₁) s₀).mp h
          simpa [← mul_assoc, h0] using this
        · intro h; apply hs2N; have := (hqcomm (s₀ * s₂) s₀).mp h
          simpa [← mul_assoc, h0] using this
        · intro h; apply h012N; exact (hqcomm (s₁ * s₂) s₀).mp h
      · refine ⟨hs1N, ?_, ?_, ?_⟩
        · intro h; apply hs0N; simpa [mul_assoc, h1] using h
        · intro h; apply h012N
          have h' : s₀ * (s₂ * s₁) ∈ N := by simpa [mul_assoc] using h
          have h'' : s₀ * (s₁ * s₂) = (s₀ * (s₂ * s₁)) * (s₁ * s₂ * s₁⁻¹ * s₂⁻¹)⁻¹ := by
            simp [mul_inv_rev, hs1i, hs2i, mul_assoc, h1, h2]
          have hc : s₁ * s₂ * s₁⁻¹ * s₂⁻¹ ∈ N := hNcomm s₁ s₂
          have : s₀ * s₁ * s₂ ∈ N := by rw [mul_assoc, h'']; exact N.mul_mem h' (N.inv_mem hc)
          exact this
        · intro h; apply hs2N; have := (hqcomm (s₁ * s₂) s₁).mp h
          simpa [← mul_assoc, h1] using this
      · refine ⟨hs2N, h012N, ?_, ?_⟩
        · intro h; apply hs0N; simpa [mul_assoc, h2] using h
        · intro h; apply hs1N; simpa [mul_assoc, h2] using h
    let q0 : Γ ⧸ N := QuotientGroup.mk s₀
    let q1 : Γ ⧸ N := QuotientGroup.mk s₁
    let q2 : Γ ⧸ N := QuotientGroup.mk s₂
    have hq0sq : q0 * q0 = 1 := by rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
    have hq1sq : q1 * q1 = 1 := by rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
    have hq2sq : q2 * q2 = 1 := by rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
    have hqcomm : ∀ x y : Γ ⧸ N, x * y = y * x := by
      intro x y
      induction x using QuotientGroup.induction_on with | H a =>
      induction y using QuotientGroup.induction_on with | H b =>
      have hc : (QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) : Γ ⧸ N) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hNcomm a b)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hc
      have h1' := congr_arg (· * (QuotientGroup.mk b : Γ ⧸ N)) hc
      simp only [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h1'
      have h2' := congr_arg (· * (QuotientGroup.mk a : Γ ⧸ N)) h1'
      simp only [mul_assoc, inv_mul_cancel, mul_one] at h2'
      exact h2'
    let Eset : Set (Γ ⧸ N) := {1, q0 * q1, q0 * q2, q1 * q2}
    have hE_mul : ∀ x ∈ Eset, ∀ y ∈ Eset, x * y ∈ Eset := by
      intro x hx y hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · left; simp
      · right; left; simp
      · right; right; left; simp
      · right; right; right; simp
      · right; left; simp
      · left; rw [mul_assoc, ← mul_assoc q1, hqcomm q1 q0, mul_assoc, hq1sq, mul_one, hq0sq]
      · right; right; right
        calc q0 * q1 * (q0 * q2) = q0 * (q1 * q0) * q2 := by simp only [mul_assoc]
          _ = q0 * (q0 * q1) * q2 := by rw [hqcomm q1 q0]
          _ = (q0 * q0) * q1 * q2 := by simp only [mul_assoc]
          _ = q1 * q2 := by rw [hq0sq, one_mul]
      · right; right; left
        calc q0 * q1 * (q1 * q2) = q0 * (q1 * q1) * q2 := by simp only [mul_assoc]
          _ = q0 * q2 := by rw [hq1sq, mul_one]
      · right; right; left; simp
      · right; right; right
        calc q0 * q2 * (q0 * q1) = q0 * (q2 * q0) * q1 := by simp only [mul_assoc]
          _ = q0 * (q0 * q2) * q1 := by rw [hqcomm q2 q0]
          _ = (q0 * q0) * (q2 * q1) := by simp only [mul_assoc]
          _ = q1 * q2 := by rw [hq0sq, one_mul, hqcomm q2 q1]
      · left; rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q0, mul_assoc, hq2sq, mul_one, hq0sq]
      · right; left
        calc q0 * q2 * (q1 * q2) = q0 * q1 * (q2 * q2) := by
              rw [mul_assoc, ← mul_assoc q2 q1, hqcomm q2 q1, mul_assoc, mul_assoc]
          _ = q0 * q1 := by rw [hq2sq, mul_one]
      · right; right; right; simp
      · right; right; left
        calc q1 * q2 * (q0 * q1) = q0 * q2 * (q1 * q1) := by
              rw [hqcomm (q1 * q2), mul_assoc, ← mul_assoc q1, hqcomm q1 q2, mul_assoc]
              simp only [mul_assoc]
          _ = q0 * q2 := by rw [hq1sq, mul_one]
      · right; left
        calc q1 * q2 * (q0 * q2) = q1 * q0 * (q2 * q2) := by
              rw [mul_assoc, ← mul_assoc q2 q0, hqcomm q2 q0, mul_assoc, mul_assoc]
          _ = q0 * q1 := by rw [hq2sq, mul_one, hqcomm q1 q0]
      · left; rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q1, mul_assoc, hq2sq, mul_one, hq1sq]
    have hE_inv : ∀ x ∈ Eset, x⁻¹ ∈ Eset := by
      intro x hx
      have hsq : x * x = 1 := by
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · rw [mul_assoc, ← mul_assoc q1, hqcomm q1 q0, mul_assoc, hq1sq, mul_one, hq0sq]
        · rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q0, mul_assoc, hq2sq, mul_one, hq0sq]
        · rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q1, mul_assoc, hq2sq, mul_one, hq1sq]
      rw [inv_eq_of_mul_eq_one_right hsq]; exact hx
    have hq_not_E : ∀ x : Γ, (x = s₀ ∨ x = s₁ ∨ x = s₂) → (QuotientGroup.mk x : Γ ⧸ N) ∉ Eset := by
      intro x hx hmem
      have hne := hq_not_even x hx
      rcases hmem with h | h | h | h
      · exact hne.1 ((QuotientGroup.eq_one_iff x).mp h)
      · exact hne.2.1 ((QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h]
          rw [mul_assoc, ← mul_assoc q1, hqcomm q1 q0, mul_assoc, hq1sq, mul_one, hq0sq]))
      · exact hne.2.2.1 ((QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h]
          rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q0, mul_assoc, hq2sq, mul_one, hq0sq]))
      · exact hne.2.2.2 ((QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h]
          rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q1, mul_assoc, hq2sq, mul_one, hq1sq]))
    have hH_dich : ∀ g : H, (QuotientGroup.mk g.1 : Γ ⧸ N) ∈ Eset ∨
        q0 * QuotientGroup.mk g.1 ∈ Eset := by
      intro ⟨g, hg⟩
      refine Subgroup.closure_induction
        (p := fun g _ => (QuotientGroup.mk g : Γ ⧸ N) ∈ Eset ∨ q0 * QuotientGroup.mk g ∈ Eset)
        ?_ ?_ ?_ ?_ hg
      · intro a ha
        rcases ha with rfl | rfl | rfl
        · right; left; exact hq0sq
        · right; right; left; rfl
        · right; right; right; left; rfl
      · left; left; exact QuotientGroup.mk_one
      · intro a b _ _ iha ihb
        rw [QuotientGroup.mk_mul]
        rcases iha with ha | ha <;> rcases ihb with hb | hb
        · left; exact hE_mul _ ha _ hb
        · right; rw [← mul_assoc, hqcomm q0, mul_assoc]; exact hE_mul _ ha _ hb
        · right; rw [← mul_assoc]; exact hE_mul _ ha _ hb
        · left
          have : (QuotientGroup.mk a : Γ ⧸ N) * QuotientGroup.mk b =
                 (q0 * QuotientGroup.mk a) * (q0 * QuotientGroup.mk b) := by
            rw [mul_assoc, ← mul_assoc (QuotientGroup.mk a) q0, hqcomm _ q0, ← mul_assoc, hq0sq, one_mul]
          rw [this]; exact hE_mul _ ha _ hb
      · intro a _ iha
        rw [QuotientGroup.mk_inv]
        rcases iha with ha | ha
        · left; exact hE_inv _ ha
        · right
          have : q0 * (QuotientGroup.mk a : Γ ⧸ N)⁻¹ = (q0 * QuotientGroup.mk a)⁻¹ := by
            rw [mul_inv_rev, hqcomm, inv_eq_of_mul_eq_one_right hq0sq]
          rw [this]; exact hE_inv _ ha
    classical
    let φ : H →* ℤˣ :=
      { toFun := fun g => if (QuotientGroup.mk g.1 : Γ ⧸ N) ∈ Eset then 1 else -1
        map_one' := by simp [Eset]
        map_mul' := by
          intro x y
          simp only [Subgroup.coe_mul, QuotientGroup.mk_mul]
          by_cases hx : (QuotientGroup.mk x.1 : Γ ⧸ N) ∈ Eset <;>
          by_cases hy : (QuotientGroup.mk y.1 : Γ ⧸ N) ∈ Eset
          · simp [hx, hy, hE_mul _ hx _ hy]
          · have hxy : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 ∉ Eset := fun h => hy (by
              have := hE_mul _ (hE_inv _ hx) _ h; simpa [← mul_assoc] using this)
            simp [hx, hy, hxy]
          · have hxy : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 ∉ Eset := fun h => hx (by
              have := hE_mul _ h _ (hE_inv _ hy); simpa [mul_assoc] using this)
            simp [hx, hy, hxy]
          · have hx' : q0 * QuotientGroup.mk x.1 ∈ Eset := (hH_dich x).resolve_left hx
            have hy' : q0 * QuotientGroup.mk y.1 ∈ Eset := (hH_dich y).resolve_left hy
            have hxy : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 ∈ Eset := by
              have : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 =
                     (q0 * QuotientGroup.mk x.1) * (q0 * QuotientGroup.mk y.1) := by
                rw [mul_assoc, ← mul_assoc (QuotientGroup.mk x.1) q0, hqcomm _ q0, ← mul_assoc, hq0sq, one_mul]
              rw [this]; exact hE_mul _ hx' _ hy'
            simp [hx, hy, hxy] }
    have hφ0 : φ s₀H = -1 := by simp [φ, hq_not_E s₀ (Or.inl rfl)]
    have hφ1 : φ s₁H = -1 := by simp [φ, hq_not_E s₁ (Or.inr (Or.inl rfl))]
    have hφ2 : φ s₂H = -1 := by simp [φ, hq_not_E s₂ (Or.inr (Or.inr rfl))]
    have hresH := klein_by_z2_bipartite_c4_c8_c16 h0H h1H h2H
      (fun h => h0ne1 (congr_arg Subtype.val h))
      (fun h => h1ne1 (congr_arg Subtype.val h))
      (fun h => h2ne1 (congr_arg Subtype.val h))
      (fun h => h01 (congr_arg Subtype.val h))
      (fun h => h02 (congr_arg Subtype.val h))
      (fun h => h12 (congr_arg Subtype.val h))
      (Subtype.ext hklein) φ hφ0 hφ1 hφ2
    have hpush : ∀ {L : ℕ},
        HasSimpleCycleOfLen (cayleyGraph H {s₀H, s₁H, s₂H} (three_inv_sym h0H h1H h2H)) L →
        HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) L := by
      intro L ⟨hL, f, hinj, hadj⟩
      refine ⟨hL, Subtype.val ∘ f, Subtype.val_injective.comp hinj, fun i => ?_⟩
      rcases hadj i with ⟨hne, hmem⟩
      refine ⟨fun h => hne (Subtype.val_injective h), ?_⟩
      rcases hmem with h | h | h
      · left; exact congr_arg Subtype.val h
      · right; left; exact congr_arg Subtype.val h
      · right; right; exact congr_arg Subtype.val h
    rcases hresH with h4 | h8 | h16
    · exact Or.inl (hpush h4)
    · exact Or.inr (Or.inl (hpush h8))
    · exact Or.inr (Or.inr (hpush h16))
  have hq0ne : (QuotientGroup.mk s₀ : Γ ⧸ N) ≠ 1 := fun h => hs0N ((QuotientGroup.eq_one_iff _).mp h)
  have hq1ne : (QuotientGroup.mk s₁ : Γ ⧸ N) ≠ 1 := fun h => hs1N ((QuotientGroup.eq_one_iff _).mp h)
  have hq2ne : (QuotientGroup.mk s₂ : Γ ⧸ N) ≠ 1 := fun h => hs2N ((QuotientGroup.eq_one_iff _).mp h)
  have hq02ne : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₂ ≠ 1 := fun h =>
    h02N ((QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_mul] using h))
  have hq12ne : (QuotientGroup.mk s₁ : Γ ⧸ N) * QuotientGroup.mk s₂ ≠ 1 := fun h =>
    h12N ((QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_mul] using h))
  have hq012ne : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ * QuotientGroup.mk s₂ ≠ 1 := fun h =>
    h012N ((QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_mul] using h))
  have hpar_ne1 : ∀ u : List (Fin 3),
      wordParity u ≠ (false, false, false) → wordParity u ≠ (true, true, false) →
      evalW s₀ s₁ s₂ u ≠ 1 := by
    intro u hp0 hp1
    apply evalW_ne_one_of_mk_ne_one N u
    rw [mk_evalW_eq_parity h0 h1 h2 N hNcomm u]
    rcases hwp : wordParity u with ⟨a, b, c⟩
    rw [hwp] at hp0 hp1
    cases a <;> cases b <;> cases c
    · exact absurd rfl hp0
    · simpa using hq2ne
    · simpa using hq1ne
    · simpa using hq12ne
    · simpa using hq0ne
    · simpa using hq02ne
    · exact absurd rfl hp1
    · simpa using hq012ne
  have h_not_01 : s₀ * s₁ ≠ 1 := fun h => h01 (by rw [← hs0i]; exact (eq_inv_of_mul_eq_one_left h).symm)
  have h_not_10 : s₁ * s₀ ≠ 1 := fun h => h01 (by rw [← hs1i]; exact eq_inv_of_mul_eq_one_left h)
  have h_not_1010 : s₁ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc01 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, mul_assoc] using this)
  have h_not_201012 : s₂ * s₀ * s₁ * s₀ * s₁ * s₂ ≠ 1 := fun h => hc01 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  have h_not_210102 : s₂ * s₁ * s₀ * s₁ * s₀ * s₂ ≠ 1 := fun h => h_not_1010 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  have h_not_201210 : s₂ * s₀ * s₁ * s₂ * s₁ * s₀ ≠ 1 := fun h => hklein (by
    have := congr_arg (· * (s₀ * s₁)) h
    simp only [mul_assoc, h0, h1, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₁ s₁, h1, one_mul] at this
    exact this)
  have h_not_210201 : s₂ * s₁ * s₀ * s₂ * s₀ * s₁ ≠ 1 := fun h => h_not_201210 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have h_not_102102 : s₁ * s₀ * s₂ * s₁ * s₀ * s₂ ≠ 1 := fun h => hsq012 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have h_not_021020 : s₀ * s₂ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => h_not_10 (by
    have h1' := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at h1'
    rw [← mul_assoc s₀ s₀, h0, one_mul] at h1'
    have h2' := congr_arg (fun z => s₂ * z * s₂) h1'
    simp only [mul_assoc, h2, mul_one, one_mul] at h2'
    rw [← mul_assoc s₂ s₂, h2, one_mul] at h2'; exact h2')
  have h_not_120121 : s₁ * s₂ * s₀ * s₁ * s₂ * s₁ ≠ 1 := fun h => h_not_01 (by
    have h1' := congr_arg (fun z => s₁ * z * s₁) h
    simp only [mul_assoc, h1, mul_one, one_mul] at h1'
    rw [← mul_assoc s₁ s₁, h1, one_mul] at h1'
    have h2' := congr_arg (fun z => s₂ * z * s₂) h1'
    simp only [mul_assoc, h2, mul_one, one_mul] at h2'
    rw [← mul_assoc s₂ s₂, h2, one_mul] at h2'; exact h2')
  let w16 : List (Fin 3) := [0, 1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 0, 2, 1, 0, 2]
  have hw16_eq1 : evalW s₀ s₁ s₂ w16 = 1 := by
    set x := s₀ * s₁ * s₀ * s₁
    set y := s₂ * s₀ * s₁ * s₂ * s₁ * s₀
    have hxN : x ∈ N := by have := hNcomm s₀ s₁; rwa [hs0i, hs1i] at this
    have hyN : y ∈ N := by
      have := hNcomm s₂ (s₀ * s₁)
      simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this
    have hxy : x * y = y * x := hNab x hxN y hyN
    have hxi : x⁻¹ = s₁ * s₀ * s₁ * s₀ := by simp [x, mul_inv_rev, hs0i, hs1i, mul_assoc]
    have hyi : y⁻¹ = s₀ * s₁ * s₂ * s₁ * s₀ * s₂ := by simp [y, mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc]
    have h1' : s₂ * s₀ * s₁ * s₂ = y * (s₀ * s₁) := by
      simp only [y, mul_assoc]; rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₁ s₁, h1, one_mul]
    have h2' : s₂ * s₁ * s₀ * s₂ = (s₁ * s₀) * y⁻¹ := by
      simp only [hyi, mul_assoc]; rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₁ s₁, h1, one_mul]
    have h3' : (s₀ * s₁) * x⁻¹ * (s₁ * s₀) = x⁻¹ := by
      simp only [hxi, mul_assoc]; rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₀ s₀, h0, one_mul]
    have hprod : x * (s₂ * s₀ * s₁ * s₂) * x⁻¹ * (s₂ * s₁ * s₀ * s₂) = 1 := by
      rw [h1', h2']
      calc x * (y * (s₀ * s₁)) * x⁻¹ * ((s₁ * s₀) * y⁻¹)
          = x * y * ((s₀ * s₁) * x⁻¹ * (s₁ * s₀)) * y⁻¹ := by simp only [mul_assoc]
        _ = x * y * x⁻¹ * y⁻¹ := by rw [h3']
        _ = y * x * x⁻¹ * y⁻¹ := by rw [hxy]
        _ = 1 := by group
    simpa [w16, evalW, x, hxi, mul_assoc] using hprod
  have hc8_of_sub : ∀ (k : Fin 8),
      evalW s₀ s₁ s₂ ((w16.drop k.val).take 8) = 1 →
      HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 := by
    intro k hk
    have hlen : ((w16.drop k.val).take 8).length = 8 := by fin_cases k <;> decide
    rw [← hlen]
    apply cayley_cycle_of_word h0 h1 h2 h1not ((w16.drop k.val).take 8) (by omega) hk
    intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> try (exfalso; omega)
    all_goals first
      | (apply hpar_ne1; decide; decide)
      | (simpa [w16, evalW, mul_assoc] using h_not_01)
      | (simpa [w16, evalW, mul_assoc] using h_not_10)
      | (simpa [w16, evalW, mul_assoc] using hc01)
      | (simpa [w16, evalW, mul_assoc] using h_not_1010)
      | (simpa [w16, evalW, mul_assoc] using h_not_201012)
      | (simpa [w16, evalW, mul_assoc] using h_not_210102)
      | (simpa [w16, evalW, mul_assoc] using h_not_201210)
      | (simpa [w16, evalW, mul_assoc] using h_not_210201)
      | (simpa [w16, evalW, mul_assoc] using hsq012)
      | (simpa [w16, evalW, mul_assoc] using h_not_102102)
      | (simpa [w16, evalW, mul_assoc] using h_not_021020)
      | (simpa [w16, evalW, mul_assoc] using h_not_120121)
  by_cases hd8 : ∃ k : Fin 8, evalW s₀ s₁ s₂ ((w16.drop k.val).take 8) = 1
  · rcases hd8 with ⟨k, hk⟩
    exact Or.inr (Or.inl (hc8_of_sub k hk))
  push_neg at hd8
  have hcomp_ne1 : ∀ (i j : Fin 16), i < j →
      evalW s₀ s₁ s₂ (w16.drop j.val ++ w16.take i.val) ≠ 1 →
      evalW s₀ s₁ s₂ ((w16.drop i.val).take (j.val - i.val)) ≠ 1 := by
    intro i j hlt hcomp hsub
    have hsplit : w16 = w16.take i.val ++ (w16.drop i.val).take (j.val - i.val) ++ w16.drop j.val := by
      rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hlt), List.take_append_drop]
    have h1' : evalW s₀ s₁ s₂ (w16.take i.val) * evalW s₀ s₁ s₂ (w16.drop j.val) = 1 := by
      have := congr_arg (evalW s₀ s₁ s₂) hsplit
      rw [hw16_eq1, evalW_append, evalW_append, hsub, mul_one] at this
      exact this.symm
    have h2' : evalW s₀ s₁ s₂ (w16.drop j.val ++ w16.take i.val) = 1 := by
      rw [evalW_append]
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right h1')
    exact hcomp h2'
  right; right
  apply cayley_cycle_of_word h0 h1 h2 h1not w16 (by decide) hw16_eq1
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; omega)
  all_goals first
    | (apply hpar_ne1; decide; decide)
    | (exact hd8 ⟨0, by omega⟩)
    | (exact hd8 ⟨1, by omega⟩)
    | (exact hd8 ⟨2, by omega⟩)
    | (exact hd8 ⟨3, by omega⟩)
    | (exact hd8 ⟨4, by omega⟩)
    | (exact hd8 ⟨5, by omega⟩)
    | (exact hd8 ⟨6, by omega⟩)
    | (exact hd8 ⟨7, by omega⟩)
    | (simpa [w16, evalW, mul_assoc] using h_not_01)
    | (simpa [w16, evalW, mul_assoc] using h_not_10)
    | (simpa [w16, evalW, mul_assoc] using hc01)
    | (simpa [w16, evalW, mul_assoc] using h_not_1010)
    | (simpa [w16, evalW, mul_assoc] using h_not_201012)
    | (simpa [w16, evalW, mul_assoc] using h_not_210102)
    | (simpa [w16, evalW, mul_assoc] using h_not_201210)
    | (simpa [w16, evalW, mul_assoc] using h_not_210201)
    | (simpa [w16, evalW, mul_assoc] using hsq012)
    | (simpa [w16, evalW, mul_assoc] using h_not_102102)
    | (simpa [w16, evalW, mul_assoc] using h_not_021020)
    | (simpa [w16, evalW, mul_assoc] using h_not_120121)
    | (apply hcomp_ne1 _ _ hij; first
        | (simpa [w16, evalW, mul_assoc] using h_not_01)
        | (simpa [w16, evalW, mul_assoc] using h_not_10)
        | (simpa [w16, evalW, mul_assoc] using hc01)
        | (simpa [w16, evalW, mul_assoc] using h_not_1010)
        | (simpa [w16, evalW, mul_assoc] using h_not_201012)
        | (simpa [w16, evalW, mul_assoc] using h_not_210102)
        | (simpa [w16, evalW, mul_assoc] using h_not_201210)
        | (simpa [w16, evalW, mul_assoc] using h_not_210201)
        | (simpa [w16, evalW, mul_assoc] using hsq012)
        | (simpa [w16, evalW, mul_assoc] using h_not_102102)
        | (simpa [w16, evalW, mul_assoc] using h_not_021020)
        | (simpa [w16, evalW, mul_assoc] using h_not_120121))

lemma cayley_three_inv_perm {Γ : Type*} [Group Γ] {a b c : Γ}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    {x y z : Γ} (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hset : ({a, b, c} : Set Γ) = {x, y, z}) {L : ℕ}
    (h : HasSimpleCycleOfLen (cayleyGraph Γ {a, b, c} (three_inv_sym ha hb hc)) L) :
    HasSimpleCycleOfLen (cayleyGraph Γ {x, y, z} (three_inv_sym hx hy hz)) L := by
  rcases h with ⟨hL, f, hinj, hadj⟩
  refine ⟨hL, f, hinj, fun i => ?_⟩
  rcases hadj i with ⟨hne, hmem⟩
  exact ⟨hne, hset ▸ hmem⟩

/-- **MAIN THEOREM 5 (Complete Metabelian 3-Involution Theorem)**:
    For EVERY metabelian group `Γ` (finite or infinite, of ANY even or odd order!) and ANY
    3 distinct involutions `s₀, s₁, s₂ ∈ Γ`, the cubic Cayley graph `Cay(Γ, {s₀, s₁, s₂})`
    contains a simple cycle of length `4`, `8`, or `16`! -/
theorem metabelian_three_involutions_c4_c8_c16
    {Γ : Type*} [Group Γ] (hmeta : IsMetabelian Γ)
    {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  rcases hmeta with ⟨N, hN, hNab, hNcomm⟩
  haveI : N.Normal := hN
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  by_cases hs0N : s₀ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N hN hNab (by simp) (by simp) (by simp)
      h01 h02 h12 ⟨s₀, by simp, hs0N⟩ with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  by_cases hs1N : s₁ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N hN hNab (by simp) (by simp) (by simp)
      h01 h02 h12 ⟨s₁, by simp, hs1N⟩ with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  by_cases hs2N : s₂ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N hN hNab (by simp) (by simp) (by simp)
      h01 h02 h12 ⟨s₂, by simp, hs2N⟩ with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  by_cases h_two : (s₀ * s₁ ∈ N ∧ s₀ * s₂ ∈ N)
  · let H : Subgroup Γ := Subgroup.closure {s₀, s₁, s₂}
    let s₀H : H := ⟨s₀, Subgroup.subset_closure (by simp)⟩
    let s₁H : H := ⟨s₁, Subgroup.subset_closure (by simp)⟩
    let s₂H : H := ⟨s₂, Subgroup.subset_closure (by simp)⟩
    have h0H : s₀H * s₀H = 1 := Subtype.ext h0
    have h1H : s₁H * s₁H = 1 := Subtype.ext h1
    have h2H : s₂H * s₂H = 1 := Subtype.ext h2
    let NH : Subgroup H := N.comap H.subtype
    have hNHab : ∀ u ∈ NH, ∀ v ∈ NH, u * v = v * u := fun u hu v hv => Subtype.ext (hNab u.1 hu v.1 hv)
    have hcover : ∀ g : H, g ∈ NH ∨ s₀H * g ∈ NH := by
      intro ⟨g, hg⟩
      refine Subgroup.closure_induction
        (p := fun g hg => (⟨g, hg⟩ : H) ∈ NH ∨ s₀H * ⟨g, hg⟩ ∈ NH) ?_ ?_ ?_ ?_ hg
      · intro a ha
        rcases ha with rfl | rfl | rfl
        · right; show s₀ * s₀ ∈ N; rw [h0]; exact N.one_mem
        · right; exact h_two.1
        · right; exact h_two.2
      · left; exact NH.one_mem
      · intro a b ha hb iha ihb
        have hconj : ∀ u ∈ NH, s₀H * u * s₀H ∈ NH := fun u hu => by
          show s₀ * u.1 * s₀ ∈ N
          have := hN.conj_mem u.1 hu s₀
          rwa [inv_eq_of_mul_eq_one_right h0] at this
        rcases iha with haN | haN <;> rcases ihb with hbN | hbN
        · left; exact NH.mul_mem haN hbN
        · right
          have : s₀H * (⟨a, ha⟩ * ⟨b, hb⟩) = (s₀H * ⟨a, ha⟩ * s₀H) * (s₀H * ⟨b, hb⟩) := by
            simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul]
          rw [this]; exact NH.mul_mem (hconj _ haN) hbN
        · right; rw [← mul_assoc]; exact NH.mul_mem haN hbN
        · left
          have : (⟨a, ha⟩ : H) * ⟨b, hb⟩ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H) * (s₀H * ⟨b, hb⟩) := by
            simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
          rw [this]; exact NH.mul_mem (hconj _ haN) hbN
      · intro a ha iha
        have hconj : ∀ u ∈ NH, s₀H * u * s₀H ∈ NH := fun u hu => by
          show s₀ * u.1 * s₀ ∈ N
          have := hN.conj_mem u.1 hu s₀
          rwa [inv_eq_of_mul_eq_one_right h0] at this
        rcases iha with haN | haN
        · left; exact NH.inv_mem haN
        · right
          have : s₀H * (⟨a, ha⟩ : H)⁻¹ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H)⁻¹ := by
            simp only [mul_inv_rev, inv_eq_of_mul_eq_one_right h0H, mul_assoc, h0H, mul_one]
          rw [this]; exact NH.inv_mem (hconj _ haN)
    have hidx2 : ∀ u v : H, u ∉ NH → v ∉ NH → u * v ∈ NH := by
      intro u v hu hv
      have hu' : s₀H * u ∈ NH := (hcover u).resolve_left hu
      have hv' : s₀H * v ∈ NH := (hcover v).resolve_left hv
      have hconj : s₀H * (s₀H * u) * s₀H ∈ NH := by
        show s₀ * (s₀ * u.1) * s₀ ∈ N
        have := hN.conj_mem (s₀ * u.1) hu' s₀
        rwa [inv_eq_of_mul_eq_one_right h0] at this
      have : u * v = (s₀H * (s₀H * u) * s₀H) * (s₀H * v) := by
        simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
      rw [this]; exact NH.mul_mem hconj hv'
    have h1notH : (1 : H) ∉ ({s₀H, s₁H, s₂H} : Set H) := by
      rintro (h | h | h)
      · exact h0ne1 (congr_arg Subtype.val h).symm
      · exact h1ne1 (congr_arg Subtype.val h).symm
      · exact h2ne1 (congr_arg Subtype.val h).symm
    have hresH := index2_abelian_cayley_c4_c8_c16 (hsym := three_inv_sym h0H h1H h2H)
      h1notH NH hNHab hidx2 (by simp) (by simp) (by simp)
      (fun h => h01 (congr_arg Subtype.val h))
      (fun h => h02 (congr_arg Subtype.val h))
      (fun h => h12 (congr_arg Subtype.val h))
    have hpush : ∀ {L : ℕ},
        HasSimpleCycleOfLen (cayleyGraph H {s₀H, s₁H, s₂H} (three_inv_sym h0H h1H h2H)) L →
        HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) L := by
      intro L ⟨hL, f, hinj, hadj⟩
      refine ⟨hL, Subtype.val ∘ f, Subtype.val_injective.comp hinj, fun i => ?_⟩
      rcases hadj i with ⟨hne, hmem⟩
      refine ⟨fun h => hne (Subtype.val_injective h), ?_⟩
      rcases hmem with h | h | h
      · left; exact congr_arg Subtype.val h
      · right; left; exact congr_arg Subtype.val h
      · right; right; exact congr_arg Subtype.val h
    rcases hresH with h4 | h8 | h16
    · exact Or.inl (hpush h4)
    · exact Or.inr (Or.inl (hpush h8))
    · exact Or.inr (Or.inr (hpush h16))
  by_cases h012N : s₀ * s₁ * s₂ ∈ N
  · exact metabelian_subcase4b_c4_c8_c16 h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12 N hNab hNcomm
      hs0N hs1N hs2N h012N
  by_cases h02N : s₀ * s₂ ∈ N
  · have h01N : s₀ * s₁ ∉ N := fun h => h_two ⟨h, h02N⟩
    have h12N : s₁ * s₂ ∉ N := fun h => h01N (by
      have : s₀ * s₁ = (s₀ * s₂) * (s₁ * s₂)⁻¹ := by
        simp [mul_inv_rev, inv_eq_of_mul_eq_one_right h2, inv_eq_of_mul_eq_one_right h1, mul_assoc, h2]
      rw [this]; exact N.mul_mem h02N (N.inv_mem h))
    have h021N : s₀ * s₂ * s₁ ∉ N := fun h => h012N (by
      have hc : s₂ * s₁ * s₂⁻¹ * s₁⁻¹ ∈ N := hNcomm s₂ s₁
      have : s₀ * s₁ * s₂ = (s₀ * s₂ * s₁) * (s₂ * s₁ * s₂⁻¹ * s₁⁻¹)⁻¹ := by
        simp [mul_inv_rev, inv_eq_of_mul_eq_one_right h1, inv_eq_of_mul_eq_one_right h2, mul_assoc, h1, h2]
      rw [this]; exact N.mul_mem h (N.inv_mem hc))
    have hres := metabelian_bipartite_main_c4_c8_c16 h0 h2 h1 h0ne1 h2ne1 h1ne1 h02 h01 h12.symm
      N hNab hNcomm hs0N hs2N hs1N h01N (by
        intro h; apply h12N; have := N.inv_mem h
        simpa [mul_inv_rev, inv_eq_of_mul_eq_one_right h1, inv_eq_of_mul_eq_one_right h2] using this) h021N
    have hset : ({s₀, s₂, s₁} : Set Γ) = {s₀, s₁, s₂} := by ext x; simp [or_comm, or_left_comm]
    rcases hres with h4 | h8 | h16
    · exact Or.inl (cayley_three_inv_perm h0 h2 h1 h0 h1 h2 hset h4)
    · exact Or.inr (Or.inl (cayley_three_inv_perm h0 h2 h1 h0 h1 h2 hset h8))
    · exact Or.inr (Or.inr (cayley_three_inv_perm h0 h2 h1 h0 h1 h2 hset h16))
  by_cases h12N : s₁ * s₂ ∈ N
  · have h01N : s₀ * s₁ ∉ N := fun h => h02N (by
      have : s₀ * s₂ = (s₀ * s₁) * (s₁ * s₂) := by simp [mul_assoc, ← mul_assoc s₁ s₁, h1]
      rw [this]; exact N.mul_mem h h12N)
    have h120N : s₁ * s₂ * s₀ ∉ N := fun h => h012N (by
      have := hN.conj_mem _ h s₀
      simpa [inv_eq_of_mul_eq_one_right h0, mul_assoc, h0] using this)
    have hres := metabelian_bipartite_main_c4_c8_c16 h1 h2 h0 h1ne1 h2ne1 h0ne1 h12 h01.symm h02.symm
      N hNab hNcomm hs1N hs2N hs0N
      (by intro h; apply h01N; have := N.inv_mem h
          simpa [mul_inv_rev, inv_eq_of_mul_eq_one_right h0, inv_eq_of_mul_eq_one_right h1] using this)
      (by intro h; apply h02N; have := N.inv_mem h
          simpa [mul_inv_rev, inv_eq_of_mul_eq_one_right h0, inv_eq_of_mul_eq_one_right h2] using this)
      h120N
    have hset : ({s₁, s₂, s₀} : Set Γ) = {s₀, s₁, s₂} := by ext x; simp [or_comm, or_left_comm]
    rcases hres with h4 | h8 | h16
    · exact Or.inl (cayley_three_inv_perm h1 h2 h0 h0 h1 h2 hset h4)
    · exact Or.inr (Or.inl (cayley_three_inv_perm h1 h2 h0 h0 h1 h2 hset h8))
    · exact Or.inr (Or.inr (cayley_three_inv_perm h1 h2 h0 h0 h1 h2 hset h16))
  exact metabelian_bipartite_main_c4_c8_c16 h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12
    N hNab hNcomm hs0N hs1N hs2N h02N h12N h012N

/-- **Corollary 5a (Erdős–Gyárfás for ALL 3-Involution Metabelian Cayley Graphs)**. -/
theorem metabelian_three_involutions_eg
    {Γ : Type*} [Group Γ] (hmeta : IsMetabelian Γ)
    {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    HasPow2Cycle (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) :=
  hasPow2Cycle_of_c4_c8_c16
    (metabelian_three_involutions_c4_c8_c16 hmeta h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12)

/-- **Corollary 5b (Elementary-Abelian-2-by-Metabelian 3-Involution Theorem)**. -/
theorem elem2_by_metabelian_three_involutions_eg
    {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    (hN2 : ∀ x ∈ N, x * x = 1)
    (hQmeta : IsMetabelian (Γ ⧸ N))
    {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    HasPow2Cycle (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) := by
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  have hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
    intro x hx y hy
    have hxy2 : (x * y) * (x * y) = 1 := hN2 (x * y) (N.mul_mem hx hy)
    have hx2 : x * x = 1 := hN2 x hx
    have hy2 : y * y = 1 := hN2 y hy
    have h := congr_arg (· * y) hxy2
    simp only [mul_assoc, hy2, mul_one, one_mul] at h
    have h' := congr_arg (· * x) h
    simp only [mul_assoc, hx2, mul_one] at h'
    exact h'
  by_cases hs0N : s₀ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N inferInstance hNab
      (by simp) (by simp) (by simp) h01 h02 h12 ⟨s₀, by simp, hs0N⟩ with h4 | h8
    · exact hasPow2Cycle_of_c4 h4
    · exact hasPow2Cycle_of_c8 h8
  by_cases hs1N : s₁ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N inferInstance hNab
      (by simp) (by simp) (by simp) h01 h02 h12 ⟨s₁, by simp, hs1N⟩ with h4 | h8
    · exact hasPow2Cycle_of_c4 h4
    · exact hasPow2Cycle_of_c8 h8
  by_cases hs2N : s₂ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N inferInstance hNab
      (by simp) (by simp) (by simp) h01 h02 h12 ⟨s₂, by simp, hs2N⟩ with h4 | h8
    · exact hasPow2Cycle_of_c4 h4
    · exact hasPow2Cycle_of_c8 h8
  by_cases hc01 : s₀⁻¹ * s₁ ∈ N
  · exact hasPow2Cycle_of_c4 (normal_elem2_same_coset_c4 h1not N hN2 (by simp) (by simp) h01 hc01)
  by_cases hc02 : s₀⁻¹ * s₂ ∈ N
  · exact hasPow2Cycle_of_c4 (normal_elem2_same_coset_c4 h1not N hN2 (by simp) (by simp) h02 hc02)
  by_cases hc12 : s₁⁻¹ * s₂ ∈ N
  · exact hasPow2Cycle_of_c4 (normal_elem2_same_coset_c4 h1not N hN2 (by simp) (by simp) h12 hc12)
  let q0 : Γ ⧸ N := QuotientGroup.mk s₀
  let q1 : Γ ⧸ N := QuotientGroup.mk s₁
  let q2 : Γ ⧸ N := QuotientGroup.mk s₂
  have hq0 : q0 * q0 = 1 := by rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
  have hq1 : q1 * q1 = 1 := by rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
  have hq2 : q2 * q2 = 1 := by rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  have hq0ne : q0 ≠ 1 := fun h => hs0N ((QuotientGroup.eq_one_iff _).mp h)
  have hq1ne : q1 ≠ 1 := fun h => hs1N ((QuotientGroup.eq_one_iff _).mp h)
  have hq2ne : q2 ≠ 1 := fun h => hs2N ((QuotientGroup.eq_one_iff _).mp h)
  have hq01 : q0 ≠ q1 := fun h => hc01 ((QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, inv_mul_cancel]))
  have hq02 : q0 ≠ q2 := fun h => hc02 ((QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, inv_mul_cancel]))
  have hq12 : q1 ≠ q2 := fun h => hc12 ((QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, inv_mul_cancel]))
  have himg : (QuotientGroup.mk '' ({s₀, s₁, s₂} : Set Γ) : Set (Γ ⧸ N)) = {q0, q1, q2} := by
    ext x; simp [q0, q1, q2]
  have hsymQ : ∀ s ∈ (QuotientGroup.mk '' ({s₀, s₁, s₂} : Set Γ) : Set (Γ ⧸ N)),
      s⁻¹ ∈ (QuotientGroup.mk '' ({s₀, s₁, s₂} : Set Γ) : Set (Γ ⧸ N)) := by
    rw [himg]; exact three_inv_sym hq0 hq1 hq2
  have hQeg : HasPow2Cycle (cayleyGraph (Γ ⧸ N) {q0, q1, q2} (three_inv_sym hq0 hq1 hq2)) :=
    metabelian_three_involutions_eg hQmeta hq0 hq1 hq2 hq0ne hq1ne hq2ne hq01 hq02 hq12
  have hQeg' : HasPow2Cycle (cayleyGraph (Γ ⧸ N) (QuotientGroup.mk '' {s₀, s₁, s₂}) hsymQ) := by
    rcases hQeg with ⟨k, hk, hL, f, hinj, hadj⟩
    refine ⟨k, hk, hL, f, hinj, fun i => ?_⟩
    rcases hadj i with ⟨hne, hmem⟩
    exact ⟨hne, himg.symm ▸ hmem⟩
  exact normal_elem2_eg_lift h1not N hN2 hsymQ hQeg'

end E64Wave9Agent2
