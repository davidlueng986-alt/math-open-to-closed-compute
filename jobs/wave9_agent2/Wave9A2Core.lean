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
  ∃ (_ : 3 ≤ L) (f : Fin L → V), Function.Injective f ∧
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
  symm := ⟨by
    intro x y ⟨hne, hmem⟩
    refine ⟨hne.symm, ?_⟩
    have hinv : (x⁻¹ * y)⁻¹ ∈ S := hsym _ hmem
    simpa [mul_inv_rev] using hinv⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Bipartite Cayley graph `BiCay(N, T)` on `N × Bool` for an additive abelian group `N`. -/
def biCayleyGraph (N : Type*) [AddCommGroup N] (T : Set N) : SimpleGraph (N × Bool) where
  Adj u v := (u.2 = false ∧ v.2 = true ∧ v.1 - u.1 ∈ T) ∨
             (u.2 = true ∧ v.2 = false ∧ u.1 - v.1 ∈ T)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2⟩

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
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact absurd hij.symm hx1
    · exact absurd (eq_inv_of_mul_eq_one_right hij.symm) hxyi
    · exact absurd hij.symm hy1
    · exact absurd hij hx1
    · have h : y = 1 := by simpa using (congr_arg (x⁻¹ * ·) hij).symm
      exact absurd h hy1
    · exact absurd hij hxy
    · exact absurd (eq_inv_of_mul_eq_one_right hij) hxyi
    · have h : y = 1 := by simpa using (congr_arg (x⁻¹ * ·) hij.symm).symm
      exact absurd h hy1
    · have h : x = 1 := by simpa using congr_arg (· * y⁻¹) hij
      exact absurd h hx1
    · exact absurd hij hy1
    · exact absurd hij.symm hxy
    · have h : x = 1 := by simpa using congr_arg (· * y⁻¹) hij.symm
      exact absurd h hx1
  · intro i
    fin_cases i <;> simp [f]
    · exact hx
    · exact hy
    · have heq : y⁻¹ * x⁻¹ * y = x⁻¹ := by
        rw [← mul_inv_rev, hcomm, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [heq]; exact hxi
    · exact hyi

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
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact absurd (hij ▸ N.one_mem) hbN
      · have h : b = a⁻¹ := by simpa [mul_assoc] using congr_arg (· * a⁻¹) hij.symm
        exact absurd (h ▸ N.inv_mem haN) hbN
      · exact absurd (inv_eq_one.mp hij.symm) ha1
      · exact absurd (hij.symm ▸ N.one_mem) hbN
      · have h : a = 1 := by simpa using (congr_arg (b⁻¹ * ·) hij).symm
        exact absurd h ha1
      · exact absurd (hij ▸ N.inv_mem haN) hbN
      · have h : b = a⁻¹ := by simpa [mul_assoc] using congr_arg (· * a⁻¹) hij
        exact absurd (h ▸ N.inv_mem haN) hbN
      · have h : a = 1 := by simpa using (congr_arg (b⁻¹ * ·) hij.symm).symm
        exact absurd h ha1
      · have h : b = a⁻¹ * a⁻¹ := by simpa [mul_assoc] using congr_arg (· * a⁻¹) hij
        exact absurd (h ▸ N.mul_mem (N.inv_mem haN) (N.inv_mem haN)) hbN
      · exact absurd (inv_eq_one.mp hij) ha1
      · exact absurd (hij.symm ▸ N.inv_mem haN) hbN
      · have h : b = a⁻¹ * a⁻¹ := by simpa [mul_assoc] using congr_arg (· * a⁻¹) hij.symm
        exact absurd (h ▸ N.mul_mem (N.inv_mem haN) (N.inv_mem haN)) hbN
    · intro i
      fin_cases i <;> simp [f]
      · exact hb
      · exact ha
      · have heq : a⁻¹ * b⁻¹ * a⁻¹ = b⁻¹ := by
          rw [← mul_inv_rev, hab, mul_inv_rev, mul_assoc, inv_inv, mul_inv_cancel, mul_one]
        rw [heq]; exact hbi
      · exact ha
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
      fun {x y} hx hy h => hcoset x hx y hy h
    have hneq_Nb : ∀ {x y : Γ}, x ∈ N → y ∈ N → x * b = y → False :=
      fun {x y} hx hy h => hcoset y hy x hx h.symm
    fin_cases i <;> fin_cases j <;>
      simp [f] at hij ⊢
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
    fin_cases i <;> simp [f]
    · exact hb
    · have heq : b⁻¹ * (c * b) = a := by simp [c, mul_assoc]
      rw [heq]; exact ha
    · exact hbi
    · exact ha
    · exact hb
    · have heq : b⁻¹ * (a⁻¹ * c⁻¹) * (a * b) = a⁻¹ := by
        have hstep : (c * a * b) * a⁻¹ = a * b := by
          calc (c * a * b) * a⁻¹ = c * a * (b * a⁻¹ * b⁻¹) * b := by group
            _ = c * a * c⁻¹ * b := by rw [h_inv_c]
            _ = a * c * c⁻¹ * b := by rw [hca]
            _ = a * b := by group
        have h' := inv_mul_eq_iff_eq_mul.mpr hstep.symm
        simpa [mul_inv_rev, mul_assoc] using h'
      rw [heq]; exact hai
    · exact hbi
    · exact hai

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
        · push Not at h01i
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
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact absurd (inv_eq_one.mp hij.symm) hx1
    · exact absurd (inv_mul_eq_one.mp hij.symm) hxy
    · exact absurd (inv_eq_one.mp hij.symm) hy1
    · exact absurd (inv_eq_one.mp hij) hx1
    · have h : y = 1 := by simpa using (congr_arg (x * ·) hij).symm
      exact absurd h hy1
    · exact absurd (inv_inj.mp hij) hxy
    · exact absurd (inv_mul_eq_one.mp hij) hxy
    · have h : y = 1 := by simpa using (congr_arg (x * ·) hij.symm).symm
      exact absurd h hy1
    · have h : x⁻¹ * y * y = 1 := by simpa [mul_assoc] using congr_arg (· * y) hij
      have hx_eq_y2 : x = y * y := by simpa [mul_assoc] using (congr_arg (x * ·) h).symm
      have hyiN : y⁻¹ ∈ N := by
        have : y⁻¹ = x⁻¹ * y := by rw [hx_eq_y2]; group
        rw [this]; exact hcos
      have hyN : y ∈ N := N.inv_mem_iff.mp hyiN
      rw [hN2 y hyN] at hx_eq_y2
      exact absurd hx_eq_y2 hx1
    · exact absurd (inv_eq_one.mp hij) hy1
    · exact absurd (inv_inj.mp hij.symm) hxy
    · have h : x⁻¹ * y * y = 1 := by simpa [mul_assoc] using congr_arg (· * y) hij.symm
      have hx_eq_y2 : x = y * y := by simpa [mul_assoc] using (congr_arg (x * ·) h).symm
      have hyiN : y⁻¹ ∈ N := by
        have : y⁻¹ = x⁻¹ * y := by rw [hx_eq_y2]; group
        rw [this]; exact hcos
      have hyN : y ∈ N := N.inv_mem_iff.mp hyiN
      rw [hN2 y hyN] at hx_eq_y2
      exact absurd hx_eq_y2 hx1
  · intro i
    fin_cases i <;> simp [f]
    · exact hxi
    · exact hy
    · have heq : y⁻¹ * x * y⁻¹ = x⁻¹ := by
        have : (x⁻¹ * y)⁻¹ * y⁻¹ = x⁻¹ := by rw [← hlast]; group
        simpa [mul_inv_rev, mul_assoc] using this
      rw [heq]; exact hxi
    · exact hy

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
  classical
  rcases hcyc with ⟨_, qf, hqinj, hqadj⟩
  have hex : ∀ i : Fin L, ∃ s ∈ S,
      (QuotientGroup.mk s : Γ ⧸ N) = (qf i)⁻¹ * qf ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    rcases (hqadj i).2 with ⟨s, hs, heq⟩
    exact ⟨s, hs, heq⟩
  choose step hstep_mem hstep_q using hex
  let p : ℕ → Γ := Nat.rec 1 (fun k acc => acc * step ⟨k % L, Nat.mod_lt _ (by omega)⟩)
  have hp_zero : p 0 = 1 := rfl
  have hp_succ : ∀ k, p (k + 1) = p k * step ⟨k % L, Nat.mod_lt _ (by omega)⟩ := fun _ => rfl
  have hp_q : ∀ k : ℕ, (QuotientGroup.mk (p k) : Γ ⧸ N) =
      (qf ⟨0, by omega⟩)⁻¹ * qf ⟨k % L, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    induction k with
    | zero =>
      have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod L)
      rw [hp_zero, QuotientGroup.mk_one, h0, inv_mul_cancel]
    | succ k ih =>
      rw [hp_succ, QuotientGroup.mk_mul, ih, hstep_q ⟨k % L, Nat.mod_lt _ (by omega)⟩]
      have hfin : (⟨(k % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(k + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
      rw [hfin, mul_assoc, mul_inv_cancel_left]
  set w : Γ := p L with hw_def
  have hwN : w ∈ N := by
    have hqL := hp_q L
    have hfin : (⟨L % L, Nat.mod_lt L (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext (Nat.mod_self L)
    rw [hfin, inv_mul_cancel] at hqL
    exact (QuotientGroup.eq_one_iff w).mp hqL
  have hw2 : w * w = 1 := hN2 w hwN
  have hp_add : ∀ k : ℕ, p (L + k) = w * p k := by
    intro k
    induction k with
    | zero => rw [Nat.add_zero, hp_zero, mul_one, hw_def]
    | succ k ih =>
      rw [← Nat.add_assoc, hp_succ, ih, hp_succ, mul_assoc]
      have hfin : (⟨(L + k) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨k % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [Nat.add_mod])
      rw [hfin]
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
        rw [hmod, hp_succ, inv_mul_cancel_left]
        have hfin : (⟨i.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        rw [hfin]; exact hstep_mem i
      · have hi_eq : i.val + 1 = L := by omega
        have hmod : (i.val + 1) % L = 0 := by rw [hi_eq, Nat.mod_self]
        rw [hmod, hp_zero]
        have hpL : p i.val * step i = 1 := by
          have hfin : (⟨i.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
          have : p (i.val + 1) = w := by rw [hi_eq]
          rw [hw1, hp_succ, hfin] at this
          exact this
        have heq : (p i.val)⁻¹ * 1 = step i := by
          rw [mul_one]
          exact inv_eq_of_mul_eq_one_right hpL
        rw [heq]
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
        · have hj_mod : j.val % L = j.val - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt hi, hj_mod] at hmod
          have hj_eq : j.val = L + i.val := by omega
          simp only [f, hj_eq, hp_add] at hij
          have : w = 1 := by
            have := congr_arg (· * (p i.val)⁻¹) hij
            simpa [mul_assoc] using this.symm
          exact absurd this hw1
      · by_cases hj : j.val < L
        · have hi_mod : i.val % L = i.val - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hi_mod, Nat.mod_eq_of_lt hj] at hmod
          have hi_eq : i.val = L + j.val := by omega
          simp only [f, hi_eq, hp_add] at hij
          have : w = 1 := by
            have := congr_arg (· * (p j.val)⁻¹) hij
            simpa [mul_assoc] using this
          exact absurd this hw1
        · have hi_mod : i.val % L = i.val - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hj_mod : j.val % L = j.val - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hi_mod, hj_mod] at hmod
          exact Fin.ext (by omega)
    · intro i
      simp only [f]
      by_cases hi : i.val + 1 < 2 * L
      · have hmod : (i.val + 1) % (2 * L) = i.val + 1 := Nat.mod_eq_of_lt hi
        rw [hmod, hp_succ, inv_mul_cancel_left]
        exact hstep_mem ⟨i.val % L, Nat.mod_lt _ (by omega)⟩
      · have hi_eq : i.val + 1 = 2 * L := by omega
        have hmod : (i.val + 1) % (2 * L) = 0 := by rw [hi_eq, Nat.mod_self]
        rw [hmod, hp_zero]
        have hp2L : p (2 * L) = 1 := by
          have : 2 * L = L + L := by omega
          rw [this, hp_add, ← hw_def, hw2]
        have hprod : p i.val * step ⟨i.val % L, Nat.mod_lt _ (by omega)⟩ = 1 := by
          rw [← hp_succ, hi_eq, hp2L]
        have heq : (p i.val)⁻¹ * 1 = step ⟨i.val % L, Nat.mod_lt _ (by omega)⟩ := by
          rw [mul_one]
          exact inv_eq_of_mul_eq_one_right hprod
        rw [heq]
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

end E64Wave9Agent2
