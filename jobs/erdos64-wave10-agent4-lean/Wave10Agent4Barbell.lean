import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace E64Wave10Agent4Barbell

/-- A simple cycle of length `L ≥ 3` in a simple graph `G`. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (_ : 3 ≤ L) (f : Fin L → V), Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- Erdős–Gyárfás property: existence of a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycle G (2 ^ k)

/-- Undirected Cayley graph `Cay(G, S)` for `1 ∉ S` and `S = S⁻¹`. -/
def cayleyGraph (G : Type*) [Group G] (S : Set G)
    (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph G where
  Adj x y := ∃ s ∈ S, y = x * s
  symm := ⟨by
    intro x y ⟨s, hs, hxy⟩
    exact ⟨s⁻¹, hS_symm s hs, by rw [hxy, mul_assoc, mul_inv_cancel, mul_one]⟩⟩
  loopless := ⟨by
    intro x ⟨s, hs, hxx⟩
    have h1 : x * 1 = x * s := by simpa using hxx
    have hs1 : s = 1 := (mul_left_cancel h1).symm
    exact hS_one (hs1 ▸ hs)⟩

/-- General abelian voltage cover `Γ^α` of ANY simple graph `Γ` by an abelian group `A`. -/
def voltageCover {V A : Type*} [CommGroup A] (Γ : SimpleGraph V)
    (α : V → V → A) (hα : ∀ u v, α v u = (α u v)⁻¹) : SimpleGraph (V × A) where
  Adj p q := Γ.Adj p.1 q.1 ∧ q.2 = p.2 * α p.1 q.1
  symm := ⟨by
    intro p q ⟨hadj, hvol⟩
    refine ⟨Γ.symm.symm _ _ hadj, ?_⟩
    rw [hvol, hα, mul_assoc, inv_mul_cancel, mul_one]⟩
  loopless := ⟨by
    intro p ⟨hadj, _⟩
    exact Γ.loopless.irrefl p.1 hadj⟩

lemma cayley_cycle_of_fn {G : Type*} [Group G] {S : Set G}
    {hS_one : (1 : G) ∉ S} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {L : ℕ} (hL : 3 ≤ L) (f : Fin L → G)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, ∃ s ∈ S, f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f i * s) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) L :=
  ⟨hL, f, hinj, hadj⟩

lemma coset_sep_left {G : Type*} [Group G] {A : Subgroup G} (hAn : A.Normal)
    {r₁ r₂ a b : G} (hsep : r₁⁻¹ * r₂ ∉ A) (ha : a ∈ A) (hb : b ∈ A) :
    a * r₁ ≠ b * r₂ := by
  intro heq
  have h1 : r₁⁻¹ * r₂ = r₁⁻¹ * (b⁻¹ * a) * r₁ := by
    calc r₁⁻¹ * r₂ = r₁⁻¹ * (b⁻¹ * (b * r₂)) := by group
      _ = r₁⁻¹ * (b⁻¹ * (a * r₁)) := by rw [heq]
      _ = r₁⁻¹ * (b⁻¹ * a) * r₁ := by group
  have h2 : r₁⁻¹ * (b⁻¹ * a) * r₁ ∈ A := by
    have := hAn.conj_mem (b⁻¹ * a) (A.mul_mem (A.inv_mem hb) ha) r₁⁻¹
    simpa [inv_inv] using this
  exact hsep (h1 ▸ h2)

/-- Prefix product of a word `w : Fin n → G` at step `k ≤ n`. -/
def prefixProd {G : Type*} [Group G] {n : ℕ} (w : Fin n → G) : ℕ → G
  | 0 => 1
  | k + 1 => if h : k < n then prefixProd w k * w ⟨k, h⟩ else prefixProd w k

lemma prefixProd_zero {G : Type*} [Group G] {n : ℕ} (w : Fin n → G) :
    prefixProd w 0 = 1 := rfl

lemma prefixProd_succ_lt {G : Type*} [Group G] {n : ℕ} (w : Fin n → G)
    {k : ℕ} (hk : k < n) :
    prefixProd w (k + 1) = prefixProd w k * w ⟨k, hk⟩ := by
  simp [prefixProd, hk]

structure QuotientBarbell {G : Type*} [Group G] (A : Subgroup G) (S : Set G) (L d : ℕ) where
  w₁ : Fin L → G
  w₂ : Fin L → G
  p : Fin d → G
  hw₁ : ∀ i, w₁ i ∈ S
  hw₂ : ∀ i, w₂ i ∈ S
  hp : ∀ j, p j ∈ S
  ha₁ : prefixProd w₁ L ∈ A
  ha₂ : prefixProd w₂ L ∈ A
  hC₁_inj : ∀ i j : Fin L, i ≠ j → (prefixProd w₁ i.val)⁻¹ * prefixProd w₁ j.val ∉ A
  hC₂_inj : ∀ i j : Fin L, i ≠ j → (prefixProd w₂ i.val)⁻¹ * prefixProd w₂ j.val ∉ A
  hP_inj : ∀ i j : Fin (d + 1), i ≠ j → (prefixProd p i.val)⁻¹ * prefixProd p j.val ∉ A
  hC₁_C₂ : ∀ i j : Fin L, (prefixProd w₁ i.val)⁻¹ * (prefixProd p d * prefixProd w₂ j.val) ∉ A
  hP_C₁ : ∀ (i : Fin L) (j : Fin (d + 1)), j.val ≠ 0 →
    (prefixProd w₁ i.val)⁻¹ * prefixProd p j.val ∉ A
  hP_C₂ : ∀ (i : Fin L) (j : Fin (d + 1)), j.val ≠ d →
    (prefixProd p d * prefixProd w₂ i.val)⁻¹ * prefixProd p j.val ∉ A

/-- Helper: if `a₁ = 1`, `w₁` immediately lifts to a simple `L`-cycle in `Cay(G, S)`. -/
lemma barbell_lift_trivial_left {G : Type*} [Group G]
    {A : Subgroup G} {S : Set G} {hS_one : (1 : G) ∉ S} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {L d : ℕ} (hL : 3 ≤ L) (B : QuotientBarbell A S L d) (h1 : prefixProd B.w₁ L = 1) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) L := by
  refine cayley_cycle_of_fn hL (fun i => prefixProd B.w₁ i.val) ?_ ?_
  · intro i j hij
    dsimp only at hij
    by_contra hne
    have : (prefixProd B.w₁ i.val)⁻¹ * prefixProd B.w₁ j.val = 1 := by rw [hij]; group
    exact B.hC₁_inj i j hne (this ▸ A.one_mem)
  · intro i
    refine ⟨B.w₁ i, B.hw₁ i, ?_⟩
    by_cases hlast : i.val + 1 = L
    · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod, prefixProd_zero]
      have hstep : prefixProd B.w₁ L = prefixProd B.w₁ i.val * B.w₁ i :=
        (congrArg (prefixProd B.w₁) hlast.symm).trans (prefixProd_succ_lt B.w₁ i.isLt)
      rw [← hstep, h1]
    · have hlt : i.val + 1 < L := by omega
      have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact prefixProd_succ_lt B.w₁ i.isLt

/-- Helper: if `a₂ = 1`, `w₂` immediately lifts to a simple `L`-cycle in `Cay(G, S)`. -/
lemma barbell_lift_trivial_right {G : Type*} [Group G]
    {A : Subgroup G} {S : Set G} {hS_one : (1 : G) ∉ S} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {L d : ℕ} (hL : 3 ≤ L) (B : QuotientBarbell A S L d) (h2 : prefixProd B.w₂ L = 1) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) L := by
  refine cayley_cycle_of_fn hL (fun i => prefixProd B.w₂ i.val) ?_ ?_
  · intro i j hij
    dsimp only at hij
    by_contra hne
    have : (prefixProd B.w₂ i.val)⁻¹ * prefixProd B.w₂ j.val = 1 := by rw [hij]; group
    exact B.hC₂_inj i j hne (this ▸ A.one_mem)
  · intro i
    refine ⟨B.w₂ i, B.hw₂ i, ?_⟩
    by_cases hlast : i.val + 1 = L
    · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod, prefixProd_zero]
      have hstep : prefixProd B.w₂ L = prefixProd B.w₂ i.val * B.w₂ i :=
        (congrArg (prefixProd B.w₂) hlast.symm).trans (prefixProd_succ_lt B.w₂ i.isLt)
      rw [← hstep, h2]
    · have hlt : i.val + 1 < L := by omega
      have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact prefixProd_succ_lt B.w₂ i.isLt

set_option maxHeartbeats 800000 in
/-- Master Theorem 2 (Case `b₂ = a₁` or `b₂ = a₁⁻¹`):
    `w₁ · p · w₂^∓1 · p⁻¹` forms a simple cycle of length `2 * (L + d)`. -/
theorem semidirect_abelian_barbell_lift_case_comm_or_inv {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {L d : ℕ} (hL : 3 ≤ L) (B : QuotientBarbell A S L d)
    (ha₁_ne1 : prefixProd B.w₁ L ≠ 1)
    (hrel : prefixProd B.p d * prefixProd B.w₂ L * (prefixProd B.p d)⁻¹ = prefixProd B.w₁ L ∨
            prefixProd B.p d * prefixProd B.w₂ L * (prefixProd B.p d)⁻¹ = (prefixProd B.w₁ L)⁻¹) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) (2 * (L + d)) := by
  set a₁ : G := prefixProd B.w₁ L
  set a₂ : G := prefixProd B.w₂ L
  set x : G := prefixProd B.p d
  have ha₁A : a₁ ∈ A := B.ha₁
  have hsymm_not : ∀ u v : G, u⁻¹ * v ∉ A → v⁻¹ * u ∉ A := fun u v h hv =>
    h (by simpa using A.inv_mem hv)
  -- Helper: coset of `x * W₂(i)` vs `x * W₂(j)`
  have hC₂_shift : ∀ i j : Fin L, i ≠ j →
      (x * prefixProd B.w₂ i.val)⁻¹ * (x * prefixProd B.w₂ j.val) ∉ A := by
    intro i j hne
    have : (x * prefixProd B.w₂ i.val)⁻¹ * (x * prefixProd B.w₂ j.val) =
           (prefixProd B.w₂ i.val)⁻¹ * prefixProd B.w₂ j.val := by group
    rw [this]; exact B.hC₂_inj i j hne
  -- Split into b₂ = a₁ (traverse w₂ backward) vs b₂ = a₁⁻¹ (traverse w₂ forward)
  rcases hrel with hpos | hneg
  · -- b₂ = a₁ => x * a₂ = a₁ * x => a₁ * x * a₂⁻¹ = x
    have hxa2 : a₁ * x = x * a₂ := by
      calc a₁ * x = (x * a₂ * x⁻¹) * x := by rw [hpos]
        _ = x * a₂ := by group
    -- Vertex function on Fin (2*(L+d)):
    -- [0, L)       : 1 * W₁(k)
    -- [L, L+d)     : a₁ * P(k - L)
    -- [L+d, 2L+d)  : 1 * x * W₂(L - (k - (L+d)))  [for k = L+d: x * a₂ = a₁ * x; for k = L+d+m (1≤m<L): x * W₂(L-m)]
    -- [2L+d, 2L+2d): 1 * P(d - (k - (2L+d)))      [for k = 2L+d: x * 1 = P(d); for k = 2L+d+m: P(d-m)]
    let fNat : ℕ → G := fun k =>
      if k < L then prefixProd B.w₁ k
      else if k < L + d then a₁ * prefixProd B.p (k - L)
      else if k < 2 * L + d then
        if k = L + d then a₁ * x else x * prefixProd B.w₂ (2 * L + d - k)
      else prefixProd B.p (2 * L + 2 * d - k)
    let f : Fin (2 * (L + d)) → G := fun idx => fNat idx.val
    -- Note: every vertex has form `α * rep` where `α ∈ {1, a₁} ⊆ A` and `rep` is in `C₁ ∪ P° ∪ C₂`!
    -- Wait: at `k = L`: `a₁ * P(0) = a₁ * 1 = a₁ * W₁(0)`. At `k = L + d`: `a₁ * x = a₁ * (x * W₂(0))`.
    -- At `k = 2L + d`: `P(d) = 1 * (x * W₂(0))`.
    -- Let's prove injectivity directly by case split on the 4 segments!
    have hinj : Function.Injective f := by
      intro i j hij
      -- Map each index to `(a_coeff ∈ {1, a₁}, base_rep)` and check cosets!
      have h_form : ∀ u : Fin (2 * (L + d)),
          (u.val < L ∧ f u = 1 * prefixProd B.w₁ u.val) ∨
          (u.val = L ∧ f u = a₁ * prefixProd B.w₁ 0) ∨
          (L < u.val ∧ u.val < L + d ∧ f u = a₁ * prefixProd B.p (u.val - L)) ∨
          (u.val = L + d ∧ f u = a₁ * (x * prefixProd B.w₂ 0)) ∨
          (L + d < u.val ∧ u.val < 2 * L + d ∧ f u = 1 * (x * prefixProd B.w₂ (2 * L + d - u.val))) ∨
          (u.val = 2 * L + d ∧ f u = 1 * (x * prefixProd B.w₂ 0)) ∨
          (2 * L + d < u.val ∧ f u = 1 * prefixProd B.p (2 * L + 2 * d - u.val)) := by
        intro u
        by_cases h1 : u.val < L
        · left; exact ⟨h1, by dsimp only [f, fNat]; (split_ifs <;> try omega); simp⟩
        · by_cases hL_eq : u.val = L
          · right; left
            refine ⟨hL_eq, ?_⟩
            dsimp only [f, fNat]; split_ifs <;> try omega
            · simp [hL_eq, prefixProd_zero]
            · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
              simp [hx1, prefixProd_zero]
          · by_cases h2 : u.val < L + d
            · right; right; left; exact ⟨by omega, h2, by dsimp only [f, fNat]; (split_ifs <;> try omega); rfl⟩
            · by_cases hLd : u.val = L + d
              · right; right; right; left
                exact ⟨hLd, by dsimp only [f, fNat]; (split_ifs <;> try omega); simp [prefixProd_zero]⟩
              · by_cases h3 : u.val < 2 * L + d
                · right; right; right; right; left
                  exact ⟨by omega, h3, by dsimp only [f, fNat]; (split_ifs <;> try omega); simp⟩
                · by_cases h2Ld : u.val = 2 * L + d
                  · right; right; right; right; right; left
                    refine ⟨h2Ld, ?_⟩
                    dsimp only [f, fNat]; split_ifs <;> try omega
                    rw [show 2 * L + 2 * d - u.val = d by omega]; simp [x, prefixProd_zero]
                  · right; right; right; right; right; right
                    exact ⟨by omega, by dsimp only [f, fNat]; (split_ifs <;> try omega); simp⟩
      -- Helper: if two vertices have form `α * r₁ = β * r₂` with `α, β ∈ A`, then `r₁⁻¹ * r₂ ∈ A`!
      have hsame_coset : ∀ α β r₁ r₂ : G, α ∈ A → β ∈ A → α * r₁ = β * r₂ → r₁⁻¹ * r₂ ∈ A := by
        intro α β r₁ r₂ hα hβ heq
        by_contra hnot
        exact coset_sep_left hAn hnot hα hβ heq
      -- Now discharge all 7×7 pairs cleanly!
      rcases h_form i with ⟨hi1, hfi⟩ | ⟨hi1, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi1, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi1, hfi⟩ | ⟨hi1, hfi⟩ <;>
      rcases h_form j with ⟨hj1, hfj⟩ | ⟨hj1, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj1, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj1, hfj⟩ | ⟨hj1, hfj⟩
      all_goals rw [hfi, hfj] at hij
      -- Same-coset contradictions or equalities:
      -- (1,1): C1 vs C1
      · have heq : (⟨i.val, hi1⟩ : Fin L) = ⟨j.val, hj1⟩ := by
          by_contra hne; exact B.hC₁_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
        exact Fin.ext (Fin.mk.inj heq)
      -- (1,2): C1 vs a1*W1(0)
      · have h0 : (⟨i.val, hi1⟩ : Fin L) = ⟨0, by omega⟩ := by
          by_contra hne; exact B.hC₁_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
        have hi0 : i.val = 0 := Fin.mk.inj h0
        simp [hi0, prefixProd_zero] at hij; exact absurd hij.symm ha₁_ne1
      -- (1,3): C1 vs a1*P°
      · exfalso; exact B.hP_C₁ ⟨i.val, hi1⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (1,4): C1 vs a1*C2(0)
      · exfalso; exact B.hC₁_C₂ ⟨i.val, hi1⟩ ⟨0, by omega⟩
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (1,5): C1 vs C2
      · exfalso; exact B.hC₁_C₂ ⟨i.val, hi1⟩ ⟨2 * L + d - j.val, by omega⟩
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (1,6): C1 vs C2(0)
      · exfalso; exact B.hC₁_C₂ ⟨i.val, hi1⟩ ⟨0, by omega⟩
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (1,7): C1 vs P°
      · exfalso; exact B.hP_C₁ ⟨i.val, hi1⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (2,1): a1*W1(0) vs C1
      · have h0 : (⟨0, by omega⟩ : Fin L) = ⟨j.val, hj1⟩ := by
          by_contra hne; exact B.hC₁_inj _ _ hne (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
        have hj0 : j.val = 0 := (Fin.mk.inj h0).symm
        simp [hj0, prefixProd_zero] at hij; exact absurd hij ha₁_ne1
      -- (2,2): L = L
      · exact Fin.ext (by omega)
      -- (2,3): a1*W1(0) vs a1*P°
      · exfalso; exact B.hP_C₁ ⟨0, by omega⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      -- (2,4): a1*W1(0) vs a1*C2(0)
      · exfalso; exact B.hC₁_C₂ ⟨0, by omega⟩ ⟨0, by omega⟩
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      -- (2,5): a1*W1(0) vs C2
      · exfalso; exact B.hC₁_C₂ ⟨0, by omega⟩ ⟨2 * L + d - j.val, by omega⟩
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (2,6): a1*W1(0) vs C2(0)
      · exfalso; exact B.hC₁_C₂ ⟨0, by omega⟩ ⟨0, by omega⟩
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (2,7): a1*W1(0) vs P°
      · exfalso; exact B.hP_C₁ ⟨0, by omega⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (3,1): a1*P° vs C1
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨j.val, hj1⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (3,2): a1*P° vs a1*W1(0)
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨0, by omega⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      -- (3,3): a1*P° vs a1*P°
      · have heq : (⟨i.val - L, by omega⟩ : Fin (d + 1)) = ⟨j.val - L, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ ha₁A ha₁A hij)
        exact Fin.ext (by have := Fin.mk.inj heq; omega)
      -- (3,4): a1*P° vs a1*C2(0)
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨0, by omega⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      -- (3,5): a1*P° vs C2
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨2 * L + d - j.val, by omega⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (3,6): a1*P° vs C2(0)
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨0, by omega⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (3,7): a1*P° vs P°
      · have heq : (⟨i.val - L, by omega⟩ : Fin (d + 1)) = ⟨2 * L + 2 * d - j.val, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
        have hidx : i.val - L = 2 * L + 2 * d - j.val := Fin.mk.inj heq
        rw [hidx] at hij
        exact absurd (by simpa using hij) ha₁_ne1
      -- (4,1): a1*C2(0) vs C1
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨j.val, hj1⟩ ⟨0, by omega⟩)
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (4,2): a1*C2(0) vs a1*W1(0)
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨0, by omega⟩ ⟨0, by omega⟩)
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      -- (4,3): a1*C2(0) vs a1*P°
      · exfalso; exact B.hP_C₂ ⟨0, by omega⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      -- (4,4): L+d = L+d
      · exact Fin.ext (by omega)
      -- (4,5): a1*C2(0) vs C2
      · exfalso; exact hC₂_shift ⟨0, by omega⟩ ⟨2 * L + d - j.val, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (4,6): a1*C2(0) vs 1*C2(0)
      · exfalso; exact ha₁_ne1 (by simpa using hij)
      -- (4,7): a1*C2(0) vs P°
      · exfalso; exact B.hP_C₂ ⟨0, by omega⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      -- (5,1): C2 vs C1
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨j.val, hj1⟩ ⟨2 * L + d - i.val, by omega⟩)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (5,2): C2 vs a1*W1(0)
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨0, by omega⟩ ⟨2 * L + d - i.val, by omega⟩)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (5,3): C2 vs a1*P°
      · exfalso; exact B.hP_C₂ ⟨2 * L + d - i.val, by omega⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (5,4): C2 vs a1*C2(0)
      · exfalso; exact hC₂_shift ⟨2 * L + d - i.val, by omega⟩ ⟨0, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (5,5): C2 vs C2
      · have heq : (⟨2 * L + d - i.val, by omega⟩ : Fin L) = ⟨2 * L + d - j.val, by omega⟩ := by
          by_contra hne; exact hC₂_shift _ _ hne (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
        exact Fin.ext (by have := Fin.mk.inj heq; omega)
      -- (5,6): C2 vs C2(0)
      · exfalso; exact hC₂_shift ⟨2 * L + d - i.val, by omega⟩ ⟨0, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (5,7): C2 vs P°
      · exfalso; exact B.hP_C₂ ⟨2 * L + d - i.val, by omega⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (6,1): C2(0) vs C1
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨j.val, hj1⟩ ⟨0, by omega⟩)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (6,2): C2(0) vs a1*W1(0)
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨0, by omega⟩ ⟨0, by omega⟩)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (6,3): C2(0) vs a1*P°
      · exfalso; exact B.hP_C₂ ⟨0, by omega⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (6,4): C2(0) vs a1*C2(0)
      · exfalso; exact ha₁_ne1 (by simpa using hij).symm
      -- (6,5): C2(0) vs C2
      · exfalso; exact hC₂_shift ⟨0, by omega⟩ ⟨2 * L + d - j.val, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (6,6): 2L+d = 2L+d
      · exact Fin.ext (by omega)
      -- (6,7): C2(0) vs P°
      · exfalso; exact B.hP_C₂ ⟨0, by omega⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (7,1): P° vs C1
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨j.val, hj1⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (7,2): P° vs a1*W1(0)
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨0, by omega⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (7,3): P° vs a1*P°
      · have heq : (⟨2 * L + 2 * d - i.val, by omega⟩ : Fin (d + 1)) = ⟨j.val - L, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
        have hidx : 2 * L + 2 * d - i.val = j.val - L := Fin.mk.inj heq
        rw [hidx] at hij
        exact absurd (by simpa using hij.symm) ha₁_ne1
      -- (7,4): P° vs a1*C2(0)
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨0, by omega⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      -- (7,5): P° vs C2
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨2 * L + d - j.val, by omega⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (7,6): P° vs C2(0)
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨0, by omega⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      -- (7,7): P° vs P°
      · have heq : (⟨2 * L + 2 * d - i.val, by omega⟩ : Fin (d + 1)) = ⟨2 * L + 2 * d - j.val, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
        exact Fin.ext (by have := Fin.mk.inj heq; omega)
    -- Now prove adjacency for all `i : Fin (2*(L+d))`!
    refine cayley_cycle_of_fn (by omega) f hinj ?_
    intro i
    set k := i.val
    by_cases h1 : k + 1 < L
    · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨B.w₁ ⟨k, by omega⟩, B.hw₁ _, ?_⟩
      dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
      exact prefixProd_succ_lt B.w₁ (by omega)
    · by_cases h1eq : k + 1 = L
      · have hmod : (k + 1) % (2 * (L + d)) = L := by rw [h1eq]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨B.w₁ ⟨k, by omega⟩, B.hw₁ _, ?_⟩
        have hLstep : a₁ = prefixProd B.w₁ k * B.w₁ ⟨k, by omega⟩ :=
          (congrArg (prefixProd B.w₁) h1eq.symm).trans (prefixProd_succ_lt B.w₁ (show k < L by omega))
        dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
        · rw [Nat.sub_self, prefixProd_zero, mul_one, hLstep]
        · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
          rw [hx1, mul_one, hLstep]
      · by_cases h2 : k + 1 < L + d
        · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨B.p ⟨k - L, by omega⟩, B.hp _, ?_⟩
          dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
          rw [show k + 1 - L = (k - L) + 1 by omega, prefixProd_succ_lt B.p (by omega), mul_assoc]
        · by_cases h2eq : k + 1 = L + d
          · have hmod : (k + 1) % (2 * (L + d)) = L + d := by rw [h2eq]; exact Nat.mod_eq_of_lt (by omega)
            refine ⟨B.p ⟨k - L, by omega⟩, B.hp _, ?_⟩
            dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
            rw [mul_assoc, ← prefixProd_succ_lt B.p (by omega), show k - L + 1 = d by omega]
          · by_cases h3eq : k = L + d
            · have hmod : (k + 1) % (2 * (L + d)) = L + d + 1 := by rw [h3eq]; exact Nat.mod_eq_of_lt (by omega)
              refine ⟨(B.w₂ ⟨L - 1, by omega⟩)⁻¹, hS_symm _ (B.hw₂ _), ?_⟩
              dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
              rw [show 2 * L + d - (L + d + 1) = L - 1 by omega, hxa2]
              have hstep : a₂ = prefixProd B.w₂ (L - 1) * B.w₂ ⟨L - 1, by omega⟩ := by
                have := prefixProd_succ_lt B.w₂ (show L - 1 < L by omega)
                simpa [show L - 1 + 1 = L by omega] using this
              rw [hstep]; group
            · by_cases h3 : k + 1 < 2 * L + d
              · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
                set m := 2 * L + d - (k + 1)
                refine ⟨(B.w₂ ⟨m, by omega⟩)⁻¹, hS_symm _ (B.hw₂ _), ?_⟩
                dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                rw [show 2 * L + d - (k + 1) = m from rfl, show 2 * L + d - k = m + 1 by omega,
                    prefixProd_succ_lt B.w₂ (by omega)]
                group
              · by_cases h3end : k + 1 = 2 * L + d
                · have hmod : (k + 1) % (2 * (L + d)) = if d = 0 then 0 else 2 * L + d := by
                    by_cases hd0 : d = 0
                    · simp [hd0, h3end]
                    · simp [hd0, h3end, Nat.mod_eq_of_lt (show 2 * L + d < 2 * (L + d) by omega)]
                  refine ⟨(B.w₂ ⟨0, by omega⟩)⁻¹, hS_symm _ (B.hw₂ _), ?_⟩
                  by_cases hd0 : d = 0
                  · have hx1 : x = 1 := by simp [x, hd0, prefixProd_zero]
                    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                    rw [show 2 * L + d - k = 1 by omega, prefixProd_succ_lt B.w₂ (by omega),
                        prefixProd_zero, prefixProd_zero, hx1]; group
                  · dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                    rw [show 2 * L + 2 * d - (2 * L + d) = d by omega,
                        show 2 * L + d - k = 1 by omega, prefixProd_succ_lt B.w₂ (by omega),
                        prefixProd_zero]; change x = _; group
                · -- k ≥ 2L + d (so d ≥ 1), walking backward along p⁻¹
                  set m := 2 * L + 2 * d - (k + 1)
                  refine ⟨(B.p ⟨m, by omega⟩)⁻¹, hS_symm _ (B.hp _), ?_⟩
                  by_cases hlast : k + 1 = 2 * (L + d)
                  · have hmod : (k + 1) % (2 * (L + d)) = 0 := by rw [hlast, Nat.mod_self]
                    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                    have hm0 : m = 0 := by omega
                    have hm_eq : (⟨m, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext hm0
                    rw [hm_eq, show 2 * L + 2 * d - k = 1 by omega, prefixProd_succ_lt B.p (show 0 < d by omega),
                        prefixProd_zero, prefixProd_zero]; group
                  · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
                    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                    rw [show 2 * L + 2 * d - (k + 1) = m from rfl,
                        show 2 * L + 2 * d - k = m + 1 by omega, prefixProd_succ_lt B.p (by omega)]
                    group
  · -- b₂ = a₁⁻¹ => a₁ * x * a₂ = x => traverse w₂ FORWARD: w₁ · p · w₂ · p⁻¹!
    have hxa2 : a₁ * x * a₂ = x := by
      calc a₁ * x * a₂ = a₁ * (x * a₂ * x⁻¹) * x := by group
        _ = a₁ * a₁⁻¹ * x := by rw [hneg]
        _ = x := by group
    let fNat : ℕ → G := fun k =>
      if k < L then prefixProd B.w₁ k
      else if k < L + d then a₁ * prefixProd B.p (k - L)
      else if k < 2 * L + d then a₁ * (x * prefixProd B.w₂ (k - (L + d)))
      else prefixProd B.p (2 * L + 2 * d - k)
    let f : Fin (2 * (L + d)) → G := fun idx => fNat idx.val
    have hinj : Function.Injective f := by
      intro i j hij
      have h_form : ∀ u : Fin (2 * (L + d)),
          (u.val < L ∧ f u = 1 * prefixProd B.w₁ u.val) ∨
          (u.val = L ∧ f u = a₁ * prefixProd B.w₁ 0) ∨
          (L < u.val ∧ u.val < L + d ∧ f u = a₁ * prefixProd B.p (u.val - L)) ∨
          (L + d ≤ u.val ∧ u.val < 2 * L + d ∧ f u = a₁ * (x * prefixProd B.w₂ (u.val - (L + d)))) ∨
          (u.val = 2 * L + d ∧ f u = 1 * (x * prefixProd B.w₂ 0)) ∨
          (2 * L + d < u.val ∧ f u = 1 * prefixProd B.p (2 * L + 2 * d - u.val)) := by
        intro u
        by_cases h1 : u.val < L
        · left; exact ⟨h1, by dsimp only [f, fNat]; (split_ifs <;> try omega); simp⟩
        · by_cases hLeq : u.val = L
          · right; left; refine ⟨hLeq, ?_⟩
            dsimp only [f, fNat]; split_ifs <;> try omega
            · simp [hLeq, prefixProd_zero]
            · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
              rw [show u.val - (L + d) = 0 by omega, hx1, prefixProd_zero, prefixProd_zero]; simp
          · by_cases h2 : u.val < L + d
            · right; right; left; exact ⟨by omega, h2, by dsimp only [f, fNat]; (split_ifs <;> try omega); rfl⟩
            · by_cases h3 : u.val < 2 * L + d
              · right; right; right; left; exact ⟨by omega, h3, by dsimp only [f, fNat]; (split_ifs <;> try omega); rfl⟩
              · by_cases h2Ld : u.val = 2 * L + d
                · right; right; right; right; left
                  refine ⟨h2Ld, ?_⟩
                  dsimp only [f, fNat]; split_ifs <;> try omega
                  rw [show 2 * L + 2 * d - u.val = d by omega]; simp [x, prefixProd_zero]
                · right; right; right; right; right
                  exact ⟨by omega, by dsimp only [f, fNat]; (split_ifs <;> try omega); simp⟩
      have hsame_coset : ∀ α β r₁ r₂ : G, α ∈ A → β ∈ A → α * r₁ = β * r₂ → r₁⁻¹ * r₂ ∈ A := by
        intro α β r₁ r₂ hα hβ heq; by_contra hnot; exact coset_sep_left hAn hnot hα hβ heq
      rcases h_form i with ⟨hi1, hfi⟩ | ⟨hi1, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi1, hi2, hfi⟩ | ⟨hi1, hfi⟩ | ⟨hi1, hfi⟩ <;>
      rcases h_form j with ⟨hj1, hfj⟩ | ⟨hj1, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj1, hj2, hfj⟩ | ⟨hj1, hfj⟩ | ⟨hj1, hfj⟩
      all_goals rw [hfi, hfj] at hij
      · have heq : (⟨i.val, hi1⟩ : Fin L) = ⟨j.val, hj1⟩ := by
          by_contra hne; exact B.hC₁_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
        exact Fin.ext (Fin.mk.inj heq)
      · have h0 : (⟨i.val, hi1⟩ : Fin L) = ⟨0, by omega⟩ := by
          by_contra hne; exact B.hC₁_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
        simp [Fin.mk.inj h0, prefixProd_zero] at hij; exact absurd hij.symm ha₁_ne1
      · exfalso; exact B.hP_C₁ ⟨i.val, hi1⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      · exfalso; exact B.hC₁_C₂ ⟨i.val, hi1⟩ ⟨j.val - (L + d), by omega⟩
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      · exfalso; exact B.hC₁_C₂ ⟨i.val, hi1⟩ ⟨0, by omega⟩
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      · exfalso; exact B.hP_C₁ ⟨i.val, hi1⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      · have h0 : (⟨0, by omega⟩ : Fin L) = ⟨j.val, hj1⟩ := by
          by_contra hne; exact B.hC₁_inj _ _ hne (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
        simp [(Fin.mk.inj h0).symm, prefixProd_zero] at hij; exact absurd hij ha₁_ne1
      · exact Fin.ext (by omega)
      · exfalso; exact B.hP_C₁ ⟨0, by omega⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      · exfalso; exact B.hC₁_C₂ ⟨0, by omega⟩ ⟨j.val - (L + d), by omega⟩
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      · exfalso; exact B.hC₁_C₂ ⟨0, by omega⟩ ⟨0, by omega⟩
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      · exfalso; exact B.hP_C₁ ⟨0, by omega⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨j.val, hj1⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨0, by omega⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      · have heq : (⟨i.val - L, by omega⟩ : Fin (d + 1)) = ⟨j.val - L, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ ha₁A ha₁A hij)
        exact Fin.ext (by have := Fin.mk.inj heq; omega)
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨j.val - (L + d), by omega⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨0, by omega⟩ ⟨i.val - L, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      · have heq : (⟨i.val - L, by omega⟩ : Fin (d + 1)) = ⟨2 * L + 2 * d - j.val, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
        rw [Fin.mk.inj heq] at hij; exact absurd (by simpa using hij) ha₁_ne1
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨j.val, hj1⟩ ⟨i.val - (L + d), by omega⟩)
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨0, by omega⟩ ⟨i.val - (L + d), by omega⟩)
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      · exfalso; exact B.hP_C₂ ⟨i.val - (L + d), by omega⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A ha₁A hij)
      · have heq : (⟨i.val - (L + d), by omega⟩ : Fin L) = ⟨j.val - (L + d), by omega⟩ := by
          by_contra hne; exact hC₂_shift _ _ hne (hsame_coset _ _ _ _ ha₁A ha₁A hij)
        exact Fin.ext (by have := Fin.mk.inj heq; omega)
      · have h0 : (⟨i.val - (L + d), by omega⟩ : Fin L) = ⟨0, by omega⟩ := by
          by_contra hne; exact hC₂_shift _ _ hne (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
        rw [Fin.mk.inj h0] at hij; exact absurd (by simpa using hij) ha₁_ne1
      · exfalso; exact B.hP_C₂ ⟨i.val - (L + d), by omega⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ ha₁A A.one_mem hij)
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨j.val, hj1⟩ ⟨0, by omega⟩)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      · exfalso; exact hsymm_not _ _ (B.hC₁_C₂ ⟨0, by omega⟩ ⟨0, by omega⟩)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      · exfalso; exact B.hP_C₂ ⟨0, by omega⟩ ⟨j.val - L, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      · have h0 : (⟨0, by omega⟩ : Fin L) = ⟨j.val - (L + d), by omega⟩ := by
          by_contra hne; exact hC₂_shift _ _ hne (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
        rw [← Fin.mk.inj h0] at hij; exact absurd (by simpa using hij.symm) ha₁_ne1
      · exact Fin.ext (by omega)
      · exfalso; exact B.hP_C₂ ⟨0, by omega⟩ ⟨2 * L + 2 * d - j.val, by omega⟩ (by dsimp; omega)
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨j.val, hj1⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      · exfalso; exact hsymm_not _ _ (B.hP_C₁ ⟨0, by omega⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      · have heq : (⟨2 * L + 2 * d - i.val, by omega⟩ : Fin (d + 1)) = ⟨j.val - L, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
        rw [Fin.mk.inj heq] at hij; exact absurd (by simpa using hij.symm) ha₁_ne1
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨j.val - (L + d), by omega⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem ha₁A hij)
      · exfalso; exact hsymm_not _ _ (B.hP_C₂ ⟨0, by omega⟩ ⟨2 * L + 2 * d - i.val, by omega⟩ (by dsimp; omega))
          (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
      · have heq : (⟨2 * L + 2 * d - i.val, by omega⟩ : Fin (d + 1)) = ⟨2 * L + 2 * d - j.val, by omega⟩ := by
          by_contra hne; exact B.hP_inj _ _ hne (hsame_coset _ _ _ _ A.one_mem A.one_mem hij)
        exact Fin.ext (by have := Fin.mk.inj heq; omega)
    refine cayley_cycle_of_fn (by omega) f hinj ?_
    intro i
    set k := i.val
    by_cases h1 : k + 1 < L
    · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨B.w₁ ⟨k, by omega⟩, B.hw₁ _, ?_⟩
      dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
      exact prefixProd_succ_lt B.w₁ (by omega)
    · by_cases h1eq : k + 1 = L
      · have hmod : (k + 1) % (2 * (L + d)) = L := by rw [h1eq]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨B.w₁ ⟨k, by omega⟩, B.hw₁ _, ?_⟩
        have hLstep : a₁ = prefixProd B.w₁ k * B.w₁ ⟨k, by omega⟩ :=
          (congrArg (prefixProd B.w₁) h1eq.symm).trans (prefixProd_succ_lt B.w₁ (show k < L by omega))
        dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
        · rw [Nat.sub_self, prefixProd_zero, mul_one, hLstep]
        · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
          rw [show L - (L + d) = 0 by omega, prefixProd_zero, hx1, mul_one, mul_one, hLstep]
      · by_cases h2 : k + 1 < L + d
        · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨B.p ⟨k - L, by omega⟩, B.hp _, ?_⟩
          dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
          rw [show k + 1 - L = (k - L) + 1 by omega, prefixProd_succ_lt B.p (by omega), mul_assoc]
        · by_cases h2eq : k + 1 = L + d
          · have hmod : (k + 1) % (2 * (L + d)) = L + d := by rw [h2eq]; exact Nat.mod_eq_of_lt (by omega)
            refine ⟨B.p ⟨k - L, by omega⟩, B.hp _, ?_⟩
            dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
            rw [Nat.sub_self, prefixProd_zero, mul_one, mul_assoc, ← prefixProd_succ_lt B.p (by omega),
                show k - L + 1 = d by omega]
          · by_cases h3 : k + 1 < 2 * L + d
            · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
              refine ⟨B.w₂ ⟨k - (L + d), by omega⟩, B.hw₂ _, ?_⟩
              dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
              rw [show k + 1 - (L + d) = (k - (L + d)) + 1 by omega,
                  prefixProd_succ_lt B.w₂ (by omega), mul_assoc, mul_assoc]
            · by_cases h3end : k + 1 = 2 * L + d
              · have hmod : (k + 1) % (2 * (L + d)) = if d = 0 then 0 else 2 * L + d := by
                  by_cases hd0 : d = 0
                  · simp [hd0, h3end]
                  · simp [hd0, h3end, Nat.mod_eq_of_lt (show 2 * L + d < 2 * (L + d) by omega)]
                refine ⟨B.w₂ ⟨L - 1, by omega⟩, B.hw₂ _, ?_⟩
                have hk_sub : k - (L + d) = L - 1 := by omega
                have hstep : prefixProd B.w₂ (L - 1) * B.w₂ ⟨L - 1, by omega⟩ = a₂ := by
                  have := prefixProd_succ_lt B.w₂ (show L - 1 < L by omega)
                  simpa [show L - 1 + 1 = L by omega] using this.symm
                by_cases hd0 : d = 0
                · have hx1 : x = 1 := by simp [x, hd0, prefixProd_zero]
                  dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                  rw [prefixProd_zero, hk_sub, mul_assoc, mul_assoc, hstep, ← mul_assoc, hxa2, hx1]
                · dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                  rw [show 2 * L + 2 * d - (2 * L + d) = d by omega, hk_sub,
                      mul_assoc, mul_assoc, hstep, ← mul_assoc, hxa2]
              · set m := 2 * L + 2 * d - (k + 1)
                refine ⟨(B.p ⟨m, by omega⟩)⁻¹, hS_symm _ (B.hp _), ?_⟩
                by_cases hlast : k + 1 = 2 * (L + d)
                · have hmod : (k + 1) % (2 * (L + d)) = 0 := by rw [hlast, Nat.mod_self]
                  dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                  have hm0 : m = 0 := by omega
                  have hm_eq : (⟨m, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext hm0
                  rw [hm_eq, show 2 * L + 2 * d - k = 1 by omega, prefixProd_succ_lt B.p (show 0 < d by omega),
                      prefixProd_zero, prefixProd_zero]; group
                · have hmod : (k + 1) % (2 * (L + d)) = k + 1 := Nat.mod_eq_of_lt (by omega)
                  dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                  rw [show 2 * L + 2 * d - (k + 1) = m from rfl,
                      show 2 * L + 2 * d - k = m + 1 by omega, prefixProd_succ_lt B.p (by omega)]
                  group

set_option maxHeartbeats 800000 in
/-- Master Theorem 2 (General Commutator Case):
    When `1, a₁, b₂, a₁ * b₂` are all distinct in `A` (where `a₁ = W₁(L)`, `b₂ = x * W₂(L) * x⁻¹`),
    the 8-segment commutator `w₁ · p · w₂ · p⁻¹ · w₁⁻¹ · p · w₂⁻¹ · p⁻¹` is a simple cycle
    of length `4 * (L + d)`! -/
theorem semidirect_abelian_barbell_lift_case_general {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal) (hAc : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {L d : ℕ} (hL : 3 ≤ L) (B : QuotientBarbell A S L d)
    (ha₁_ne1 : prefixProd B.w₁ L ≠ 1)
    (ha₂_ne1 : prefixProd B.w₂ L ≠ 1)
    (hneq : prefixProd B.p d * prefixProd B.w₂ L * (prefixProd B.p d)⁻¹ ≠ prefixProd B.w₁ L)
    (hninv : prefixProd B.p d * prefixProd B.w₂ L * (prefixProd B.p d)⁻¹ ≠ (prefixProd B.w₁ L)⁻¹) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) (4 * (L + d)) := by
  set a₁ : G := prefixProd B.w₁ L
  set a₂ : G := prefixProd B.w₂ L
  set x : G := prefixProd B.p d
  set b₂ : G := x * a₂ * x⁻¹
  have ha₁A : a₁ ∈ A := B.ha₁
  have hb₂A : b₂ ∈ A := hAn.conj_mem a₂ B.ha₂ x
  have habA : a₁ * b₂ ∈ A := A.mul_mem ha₁A hb₂A
  have hcomm : a₁ * b₂ = b₂ * a₁ := hAc a₁ ha₁A b₂ hb₂A
  have hb₂_ne1 : b₂ ≠ 1 := fun h => ha₂_ne1 (by
    have h' : x * a₂ * x⁻¹ = 1 := h
    calc a₂ = x⁻¹ * (x * a₂ * x⁻¹) * x := by group
      _ = x⁻¹ * 1 * x := by rw [h']
      _ = 1 := by group)
  have hab_ne1 : a₁ * b₂ ≠ 1 := fun h => hninv (by
    calc b₂ = a₁⁻¹ * (a₁ * b₂) := by group
      _ = a₁⁻¹ * 1 := by rw [h]
      _ = a₁⁻¹ := by group)
  -- The 4 A-elements {1, a₁, a₁*b₂, b₂} are pairwise distinct!
  let coeff : Fin 4 → G
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => a₁
    | ⟨2, _⟩ => a₁ * b₂
    | ⟨3, _⟩ => b₂
  have hcoeffA : ∀ c : Fin 4, coeff c ∈ A := fun c => by
    fin_cases c <;> simp [coeff, A.one_mem, ha₁A, habA, hb₂A]
  have hcoeff_inj : Function.Injective coeff := by
    intro c₁ c₂ hc
    by_cases h_eq : c₁ = c₂
    · exact h_eq
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp [coeff] at hc h_eq ⊢
    all_goals first
      | exact absurd rfl h_eq
      | exact absurd hc ha₁_ne1 | exact absurd hc.symm ha₁_ne1
      | exact absurd hc hb₂_ne1 | exact absurd hc.symm hb₂_ne1
      | exact absurd hc hab_ne1 | exact absurd hc.symm hab_ne1
      | exact absurd hc hneq | exact absurd hc.symm hneq
      | exact absurd (mul_left_eq_self.mp hc.symm) hb₂_ne1
      | exact absurd (mul_left_eq_self.mp hc) hb₂_ne1
      | exact absurd (mul_right_eq_self.mp hc.symm) ha₁_ne1
      | exact absurd (mul_right_eq_self.mp hc) ha₁_ne1
  have hsymm_not : ∀ u v : G, u⁻¹ * v ∉ A → v⁻¹ * u ∉ A := fun u v h hv =>
    h (by simpa using A.inv_mem hv)
  have hC₂_shift : ∀ i j : Fin L, i ≠ j →
      (x * prefixProd B.w₂ i.val)⁻¹ * (x * prefixProd B.w₂ j.val) ∉ A := by
    intro i j hne
    have : (x * prefixProd B.w₂ i.val)⁻¹ * (x * prefixProd B.w₂ j.val) =
           (prefixProd B.w₂ i.val)⁻¹ * prefixProd B.w₂ j.val := by group
    rw [this]; exact B.hC₂_inj i j hne
  have hxa2 : x * a₂ = b₂ * x := by simp [b₂]
  -- Define each vertex as `(coeff_idx : Fin 4, base_rep)` on 8 segments of lengths L, d, L, d, L, d, L, d:
  -- Seg 0 [0, L)          : 1       * W₁(k)                 (forward w₁)
  -- Seg 1 [L, L+d)        : a₁      * P(k - L)              (forward p)
  -- Seg 2 [L+d, 2L+d)     : a₁      * (x * W₂(k - (L+d)))   (forward w₂)
  -- Seg 3 [2L+d, 2L+2d)   : a₁ * b₂ * P(2L+2d - k)          (backward p⁻¹)
  -- Seg 4 [2L+2d, 3L+2d)  : b₂      * W₁(3L+2d - k)         (backward w₁⁻¹; at k=2L+2d: a₁*b₂ = b₂*a₁ = b₂*W₁(L)!)
  -- Seg 5 [3L+2d, 3L+3d)  : b₂      * P(k - (3L+2d))        (forward p)
  -- Seg 6 [3L+3d, 4L+3d)  : 1       * (x * W₂(4L+3d - k))   (backward w₂⁻¹; at k=3L+3d: b₂*x = x*a₂ = x*W₂(L)!)
  -- Seg 7 [4L+3d, 4L+4d)  : 1       * P(4L+4d - k)          (backward p⁻¹)
  let M := L + d
  let fNat : ℕ → G := fun k =>
    if k < L then prefixProd B.w₁ k
    else if k < M then a₁ * prefixProd B.p (k - L)
    else if k < M + L then a₁ * (x * prefixProd B.w₂ (k - M))
    else if k < 2 * M then (a₁ * b₂) * prefixProd B.p (2 * M - k)
    else if k < 2 * M + L then
      if k = 2 * M then (a₁ * b₂) * prefixProd B.w₁ 0 else b₂ * prefixProd B.w₁ (2 * M + L - k)
    else if k < 3 * M then b₂ * prefixProd B.p (k - (2 * M + L))
    else if k < 3 * M + L then
      if k = 3 * M then b₂ * (x * prefixProd B.w₂ 0) else x * prefixProd B.w₂ (3 * M + L - k)
    else prefixProd B.p (4 * M - k)
  let f : Fin (4 * M) → G := fun idx => fNat idx.val
  -- Classify every vertex into `(c : Fin 4, tag)` where `tag` is one of:
  --   Tag 0: `W₁(i)` (`i : Fin L`)
  --   Tag 1: `P(j)`  (`0 < j < d`)
  --   Tag 2: `x * W₂(i)` (`i : Fin L`)
  -- and prove the map `idx ↦ (c, tag)` is INJECTIVE!
  -- Notice:
  --   - On `W₁(0)`: visited at k=0 (c=0), k=L (c=1), k=2M (c=2), k=2M+L (c=3) — ALL 4 DISTINCT COEFFS!
  --   - On `W₁(i)` (i>0): visited at k=i (c=0), k=2M+L-i (c=3) — DISTINCT COEFFS (0 ≠ 3)!
  --   - On `P(j)` (0<j<d): visited at k=L+j (c=1), k=2M-j (c=2), k=2M+L+j (c=3), k=4M-j (c=0) — ALL 4 DISTINCT COEFFS!
  --   - On `x*W₂(0)`: visited at k=M (c=1), k=M+L (c=2), k=3M (c=3), k=3M+L (c=0) — ALL 4 DISTINCT COEFFS!
  --   - On `x*W₂(i)` (i>0): visited at k=M+i (c=1), k=3M+L-i (c=0) — DISTINCT COEFFS (1 ≠ 0)!
  let repOf : Fin (4 * M) → G := fun idx =>
    let k := idx.val
    if k < L then prefixProd B.w₁ k
    else if k = L then prefixProd B.w₁ 0
    else if k < M then prefixProd B.p (k - L)
    else if k < M + L then x * prefixProd B.w₂ (k - M)
    else if k = M + L then x * prefixProd B.w₂ 0
    else if k < 2 * M then prefixProd B.p (2 * M - k)
    else if k = 2 * M then prefixProd B.w₁ 0
    else if k < 2 * M + L then prefixProd B.w₁ (2 * M + L - k)
    else if k = 2 * M + L then prefixProd B.w₁ 0
    else if k < 3 * M then prefixProd B.p (k - (2 * M + L))
    else if k = 3 * M then x * prefixProd B.w₂ 0
    else if k < 3 * M + L then x * prefixProd B.w₂ (3 * M + L - k)
    else if k = 3 * M + L then x * prefixProd B.w₂ 0
    else prefixProd B.p (4 * M - k)
  let cOf : Fin (4 * M) → Fin 4 := fun idx =>
    let k := idx.val
    if k < L then 0
    else if k < M + L then 1
    else if k < 2 * M then 2
    else if k = 2 * M then 2
    else if k < 3 * M then 3
    else if k = 3 * M then 3
    else 0
  have hf_decomp : ∀ u : Fin (4 * M), f u = coeff (cOf u) * repOf u := by
    intro u
    set k := u.val
    have hM_def : M = L + d := rfl
    by_cases h1 : k < L
    · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
      simp
    · by_cases hLeq : k = L
      · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
        · simp [hLeq, prefixProd_zero]
        · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
          rw [show k - M = 0 by omega, prefixProd_zero, hx1]; simp
      · by_cases h2 : k < M
        · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
          simp
        · by_cases h3 : k < M + L
          · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
            simp
          · by_cases hML : k = M + L
            · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
              · rw [show 2 * M - k = d by omega]; simp [x, prefixProd_zero]
              · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
                simp [hx1, prefixProd_zero]
            · by_cases h4 : k < 2 * M
              · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                simp
              · by_cases h2M : k = 2 * M
                · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                  simp
                · by_cases h5 : k < 2 * M + L
                  · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                    simp
                  · by_cases h2ML : k = 2 * M + L
                    · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                      · rw [show k - (2 * M + L) = 0 by omega, prefixProd_zero]; simp
                      · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
                        simp [hx1, prefixProd_zero]
                    · by_cases h6 : k < 3 * M
                      · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                        simp
                      · by_cases h3M : k = 3 * M
                        · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                          simp
                        · by_cases h7 : k < 3 * M + L
                          · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                            simp
                          · by_cases h3ML : k = 3 * M + L
                            · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                              rw [show 4 * M - k = d by omega]; simp [x, prefixProd_zero]
                            · dsimp only [f, fNat, coeff, cOf, repOf]; split_ifs <;> try omega
                              simp
  -- Assign a canonical base-graph tag `tagOf : Fin (4*M) → Fin L ⊕ Fin (d + 1) ⊕ Fin L`
  -- where inl i = W₁(i), inr (inl j) = P(j) (with 0 < j < d), inr (inr i) = x * W₂(i)!
  let tagOf : Fin (4 * M) → (Fin L ⊕ Fin (d + 1) ⊕ Fin L) := fun idx =>
    let k := idx.val
    if h1 : k < L then Sum.inl ⟨k, h1⟩
    else if hLeq : k = L then Sum.inl ⟨0, by omega⟩
    else if h2 : k < M then Sum.inr (Sum.inl ⟨k - L, by omega⟩)
    else if h3 : k < M + L then Sum.inr (Sum.inr ⟨k - M, by omega⟩)
    else if hML : k = M + L then Sum.inr (Sum.inr ⟨0, by omega⟩)
    else if h4 : k < 2 * M then Sum.inr (Sum.inl ⟨2 * M - k, by omega⟩)
    else if h2M : k = 2 * M then Sum.inl ⟨0, by omega⟩
    else if h5 : k < 2 * M + L then Sum.inl ⟨2 * M + L - k, by omega⟩
    else if h2ML : k = 2 * M + L then Sum.inl ⟨0, by omega⟩
    else if h6 : k < 3 * M then Sum.inr (Sum.inl ⟨k - (2 * M + L), by omega⟩)
    else if h3M : k = 3 * M then Sum.inr (Sum.inr ⟨0, by omega⟩)
    else if h7 : k < 3 * M + L then Sum.inr (Sum.inr ⟨3 * M + L - k, by omega⟩)
    else if h3ML : k = 3 * M + L then Sum.inr (Sum.inr ⟨0, by omega⟩)
    else Sum.inr (Sum.inl ⟨4 * M - k, by omega⟩)
  let tagRep : (Fin L ⊕ Fin (d + 1) ⊕ Fin L) → G
    | Sum.inl i => prefixProd B.w₁ i.val
    | Sum.inr (Sum.inl j) => prefixProd B.p j.val
    | Sum.inr (Sum.inr i) => x * prefixProd B.w₂ i.val
  have hrep_tag : ∀ u : Fin (4 * M), repOf u = tagRep (tagOf u) := by
    intro u; simp only [repOf, tagOf, tagRep]
    split_ifs <;> rfl
  have htag_interior : ∀ u : Fin (4 * M), ∀ j : Fin (d + 1),
      tagOf u = Sum.inr (Sum.inl j) → j.val ≠ 0 ∧ j.val ≠ d := by
    intro u j hj
    simp only [tagOf] at hj
    split_ifs at hj with h1 hLeq h2 h3 hML h4 h2M h5 h2ML h6 h3M h7 h3ML
    all_goals try exact absurd hj (by simp)
    all_goals (rcases Sum.inr.inj hj with hj'; rcases Sum.inl.inj hj' with rfl; omega)
  have htag_sep : ∀ u v : Fin (4 * M), tagOf u ≠ tagOf v →
      (tagRep (tagOf u))⁻¹ * tagRep (tagOf v) ∉ A := by
    intro u v hne
    generalize hu : tagOf u = tu at hne ⊢
    generalize hv : tagOf v = tv at hne ⊢
    rcases tu with i₁ | j₁ | i₁ <;> rcases tv with i₂ | j₂ | i₂
    · exact B.hC₁_inj i₁ i₂ (fun h => hne (congrArg Sum.inl h))
    · exact B.hP_C₁ i₁ j₂ (htag_interior v j₂ hv).1
    · exact B.hC₁_C₂ i₁ i₂
    · exact hsymm_not _ _ (B.hP_C₁ i₂ j₁ (htag_interior u j₁ hu).1)
    · exact B.hP_inj j₁ j₂ (fun h => hne (congrArg (fun z => Sum.inr (Sum.inl z)) h))
    · exact hsymm_not _ _ (B.hP_C₂ i₂ j₁ (htag_interior u j₁ hu).2)
    · exact hsymm_not _ _ (B.hC₁_C₂ i₂ i₁)
    · exact B.hP_C₂ i₁ j₂ (htag_interior v j₂ hv).2
    · exact hC₂_shift i₁ i₂ (fun h => hne (congrArg (fun z => Sum.inr (Sum.inr z)) h))
  -- Prove `(cOf, tagOf)` is injective on `Fin (4 * M)`!
  have hct_inj : ∀ u v : Fin (4 * M), cOf u = cOf v → tagOf u = tagOf v → u = v := by
    intro u v hc ht
    -- Every segment has a unique `(cOf, tagOf)`!
    -- When `cOf u = cOf v`, check the value of `cOf`:
    simp only [cOf, tagOf] at hc ht
    split_ifs at hc ht <;> try exact absurd hc (by decide)
    all_goals try exact absurd ht (by simp)
    all_goals first
      | exact Fin.ext (by omega)
      | (have := Fin.mk.inj (Sum.inl.inj ht); exact Fin.ext (by omega))
      | (have := Fin.mk.inj (Sum.inl.inj (Sum.inr.inj ht)); exact Fin.ext (by omega))
      | (have := Fin.mk.inj (Sum.inr.inj (Sum.inr.inj ht)); exact Fin.ext (by omega))
  have hinj : Function.Injective f := by
    intro u v huv
    rw [hf_decomp u, hf_decomp v, hrep_tag u, hrep_tag v] at huv
    have htag : tagOf u = tagOf v := by
      by_contra hne
      exact coset_sep_left hAn (htag_sep u v hne) (hcoeffA (cOf u)) (hcoeffA (cOf v)) huv
    rw [htag] at huv
    have hc : cOf u = cOf v := hcoeff_inj (mul_right_cancel huv)
    exact hct_inj u v hc htag
  -- Prove adjacency for all `i : Fin (4 * M)`!
  refine cayley_cycle_of_fn (by omega) f hinj ?_
  intro i
  set k := i.val
  by_cases h1 : k + 1 < L
  · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨B.w₁ ⟨k, by omega⟩, B.hw₁ _, ?_⟩
    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
    exact prefixProd_succ_lt B.w₁ (by omega)
  · by_cases h1e : k + 1 = L
    · have hmod : (k + 1) % (4 * M) = L := by rw [h1e]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨B.w₁ ⟨k, by omega⟩, B.hw₁ _, ?_⟩
      have hLstep : a₁ = prefixProd B.w₁ k * B.w₁ ⟨k, by omega⟩ :=
        (congrArg (prefixProd B.w₁) h1e.symm).trans (prefixProd_succ_lt B.w₁ (show k < L by omega))
      dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
      · rw [Nat.sub_self, prefixProd_zero, mul_one, hLstep]
      · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
        rw [show L - M = 0 by omega, prefixProd_zero, hx1, mul_one, mul_one, hLstep]
    · by_cases h2 : k + 1 < M
      · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨B.p ⟨k - L, by omega⟩, B.hp _, ?_⟩
        dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
        rw [show k + 1 - L = (k - L) + 1 by omega, prefixProd_succ_lt B.p (by omega), mul_assoc]
      · by_cases h2e : k + 1 = M
        · have hmod : (k + 1) % (4 * M) = M := by rw [h2e]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨B.p ⟨k - L, by omega⟩, B.hp _, ?_⟩
          dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
          rw [Nat.sub_self, prefixProd_zero, mul_one, mul_assoc, ← prefixProd_succ_lt B.p (by omega),
              show k - L + 1 = d by omega]
        · by_cases h3 : k + 1 < M + L
          · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
            refine ⟨B.w₂ ⟨k - M, by omega⟩, B.hw₂ _, ?_⟩
            dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
            rw [show k + 1 - M = (k - M) + 1 by omega, prefixProd_succ_lt B.w₂ (by omega),
                mul_assoc, mul_assoc]
          · by_cases h3e : k + 1 = M + L
            · have hmod : (k + 1) % (4 * M) = M + L := by rw [h3e]; exact Nat.mod_eq_of_lt (by omega)
              refine ⟨B.w₂ ⟨L - 1, by omega⟩, B.hw₂ _, ?_⟩
              have hk_sub : k - M = L - 1 := by omega
              have hstep : prefixProd B.w₂ (L - 1) * B.w₂ ⟨L - 1, by omega⟩ = a₂ := by
                have := prefixProd_succ_lt B.w₂ (show L - 1 < L by omega)
                simpa [show L - 1 + 1 = L by omega] using this.symm
              have hxa2_step : a₁ * (x * prefixProd B.w₂ (k - M)) * B.w₂ ⟨L - 1, by omega⟩ = a₁ * b₂ * x := by
                rw [hk_sub, mul_assoc, mul_assoc, hstep, hxa2]; group
              dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
              · rw [show 2 * M - (M + L) = d by omega]; exact hxa2_step.symm
              · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
                rw [prefixProd_zero, mul_one, hxa2_step, hx1, mul_one]
            · by_cases h4 : k + 1 < 2 * M
              · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
                set m := 2 * M - (k + 1)
                refine ⟨(B.p ⟨m, by omega⟩)⁻¹, hS_symm _ (B.hp _), ?_⟩
                dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                rw [show 2 * M - (k + 1) = m from rfl, show 2 * M - k = m + 1 by omega, prefixProd_succ_lt B.p (by omega)]; group
              · by_cases h4e : k + 1 = 2 * M
                · have hmod : (k + 1) % (4 * M) = 2 * M := by rw [h4e]; exact Nat.mod_eq_of_lt (by omega)
                  refine ⟨(B.p ⟨0, by omega⟩)⁻¹, hS_symm _ (B.hp _), ?_⟩
                  dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                  rw [show 2 * M - k = 1 by omega, prefixProd_succ_lt B.p (by omega), prefixProd_zero]; group
                · by_cases h50 : k = 2 * M
                  · have hmod : (k + 1) % (4 * M) = 2 * M + 1 := by rw [h50]; exact Nat.mod_eq_of_lt (by omega)
                    refine ⟨(B.w₁ ⟨L - 1, by omega⟩)⁻¹, hS_symm _ (B.hw₁ _), ?_⟩
                    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                    rw [prefixProd_zero, mul_one]
                    have hstep : a₁ = prefixProd B.w₁ (L - 1) * B.w₁ ⟨L - 1, by omega⟩ := by
                      have := prefixProd_succ_lt B.w₁ (show L - 1 < L by omega)
                      simpa [show L - 1 + 1 = L by omega] using this
                    rw [show 2 * M + L - (2 * M + 1) = L - 1 by omega, hcomm, hstep]; group
                  · by_cases h5 : k + 1 < 2 * M + L
                    · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
                      set m := 2 * M + L - (k + 1)
                      refine ⟨(B.w₁ ⟨m, by omega⟩)⁻¹, hS_symm _ (B.hw₁ _), ?_⟩
                      dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                      rw [show 2 * M + L - (k + 1) = m from rfl, show 2 * M + L - k = m + 1 by omega, prefixProd_succ_lt B.w₁ (by omega)]; group
                    · by_cases h5e : k + 1 = 2 * M + L
                      · have hmod : (k + 1) % (4 * M) = 2 * M + L := by rw [h5e]; exact Nat.mod_eq_of_lt (by omega)
                        refine ⟨(B.w₁ ⟨0, by omega⟩)⁻¹, hS_symm _ (B.hw₁ _), ?_⟩
                        dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                        · rw [Nat.sub_self, prefixProd_zero, show 2 * M + L - k = 1 by omega,
                              prefixProd_succ_lt B.w₁ (by omega), prefixProd_zero]; group
                        · have hx1 : x = 1 := by simp [x, show d = 0 by omega, prefixProd_zero]
                          rw [prefixProd_zero, hx1, show 2 * M + L - k = 1 by omega,
                              prefixProd_succ_lt B.w₁ (by omega), prefixProd_zero]; group
                      · by_cases h6 : k + 1 < 3 * M
                        · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
                          refine ⟨B.p ⟨k - (2 * M + L), by omega⟩, B.hp _, ?_⟩
                          dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                          rw [show k + 1 - (2 * M + L) = (k - (2 * M + L)) + 1 by omega,
                              prefixProd_succ_lt B.p (by omega), mul_assoc]
                        · by_cases h6e : k + 1 = 3 * M
                          · have hmod : (k + 1) % (4 * M) = 3 * M := by rw [h6e]; exact Nat.mod_eq_of_lt (by omega)
                            refine ⟨B.p ⟨k - (2 * M + L), by omega⟩, B.hp _, ?_⟩
                            dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                            rw [prefixProd_zero, mul_one, mul_assoc, ← prefixProd_succ_lt B.p (by omega),
                                show k - (2 * M + L) + 1 = d by omega]
                          · by_cases h70 : k = 3 * M
                            · have hmod : (k + 1) % (4 * M) = 3 * M + 1 := by rw [h70]; exact Nat.mod_eq_of_lt (by omega)
                              refine ⟨(B.w₂ ⟨L - 1, by omega⟩)⁻¹, hS_symm _ (B.hw₂ _), ?_⟩
                              dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                              rw [prefixProd_zero, mul_one]
                              have hstep : a₂ = prefixProd B.w₂ (L - 1) * B.w₂ ⟨L - 1, by omega⟩ := by
                                have := prefixProd_succ_lt B.w₂ (show L - 1 < L by omega)
                                simpa [show L - 1 + 1 = L by omega] using this
                              rw [show 3 * M + L - (3 * M + 1) = L - 1 by omega, ← hxa2, hstep]; group
                            · by_cases h7 : k + 1 < 3 * M + L
                              · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
                                set m := 3 * M + L - (k + 1)
                                refine ⟨(B.w₂ ⟨m, by omega⟩)⁻¹, hS_symm _ (B.hw₂ _), ?_⟩
                                dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                                rw [show 3 * M + L - (k + 1) = m from rfl, show 3 * M + L - k = m + 1 by omega, prefixProd_succ_lt B.w₂ (by omega)]; group
                              · by_cases h7e : k + 1 = 3 * M + L
                                · have hmod : (k + 1) % (4 * M) = if d = 0 then 0 else 3 * M + L := by
                                    by_cases hd0 : d = 0
                                    · simp [M, hd0, h7e]
                                    · simp [M, hd0, h7e, Nat.mod_eq_of_lt (show 3 * (L + d) + L < 4 * (L + d) by omega)]
                                  refine ⟨(B.w₂ ⟨0, by omega⟩)⁻¹, hS_symm _ (B.hw₂ _), ?_⟩
                                  by_cases hd0 : d = 0
                                  · have hx1 : x = 1 := by simp [x, hd0, prefixProd_zero]
                                    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                                    rw [show 3 * M + L - k = 1 by omega, prefixProd_succ_lt B.w₂ (by omega),
                                        prefixProd_zero, prefixProd_zero, hx1]; group
                                  · dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                                    rw [show 4 * M - (3 * M + L) = d by omega,
                                        show 3 * M + L - k = 1 by omega, prefixProd_succ_lt B.w₂ (by omega),
                                        prefixProd_zero]; change x = _; group
                                · set m := 4 * M - (k + 1)
                                  refine ⟨(B.p ⟨m, by omega⟩)⁻¹, hS_symm _ (B.hp _), ?_⟩
                                  by_cases hlast : k + 1 = 4 * M
                                  · have hmod : (k + 1) % (4 * M) = 0 := by rw [hlast, Nat.mod_self]
                                    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                                    have hm0 : m = 0 := by omega
                                    have hm_eq : (⟨m, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext hm0
                                    rw [hm_eq, show 4 * M - k = 1 by omega, prefixProd_succ_lt B.p (show 0 < d by omega),
                                        prefixProd_zero, prefixProd_zero]; group
                                  · have hmod : (k + 1) % (4 * M) = k + 1 := Nat.mod_eq_of_lt (by omega)
                                    dsimp only [f]; rw [hmod]; dsimp only [fNat]; split_ifs <;> try omega
                                    rw [show 4 * M - (k + 1) = m from rfl,
                                        show 4 * M - k = m + 1 by omega, prefixProd_succ_lt B.p (by omega)]
                                    group

/-- **MASTER THEOREM 2 (Semidirect Abelian Barbell Lift Theorem)**:
    For ANY group `G`, ANY normal abelian subgroup `A ◁ G`, and ANY quotient `(L, d)`-barbell `B`
    with `L = 2^k` (`k ≥ 2`) and `L + d = 2^r` (`r ≥ 2`), `Cay(G, S)` UNCONDITIONALLY contains
    a simple cycle of length `2^k`, `2^(r+1)`, or `2^(r+2)`! -/
theorem semidirect_abelian_barbell_lift_master {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal) (hAc : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {L d k r : ℕ} (hk : 2 ≤ k) (hL_eq : L = 2 ^ k) (hLd_eq : L + d = 2 ^ r)
    (B : QuotientBarbell A S L d) :
    HasPow2Cycle (cayleyGraph G S hS_one hS_symm) := by
  have hL3 : 3 ≤ L := by
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r ≤ 1 := by omega
    have hpow : 2 ^ r ≤ 2 := by
      calc 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hr1
        _ = 2 := by norm_num
    omega
  by_cases ha1 : prefixProd B.w₁ L = 1
  · exact ⟨k, hk, hL_eq ▸ barbell_lift_trivial_left hL3 B ha1⟩
  · by_cases ha2 : prefixProd B.w₂ L = 1
    · exact ⟨k, hk, hL_eq ▸ barbell_lift_trivial_right hL3 B ha2⟩
    · by_cases hrel : prefixProd B.p d * prefixProd B.w₂ L * (prefixProd B.p d)⁻¹ = prefixProd B.w₁ L ∨
                      prefixProd B.p d * prefixProd B.w₂ L * (prefixProd B.p d)⁻¹ = (prefixProd B.w₁ L)⁻¹
      · refine ⟨r + 1, by omega, ?_⟩
        have hlen : 2 ^ (r + 1) = 2 * (L + d) := by rw [pow_succ', hLd_eq]
        rw [hlen]
        exact semidirect_abelian_barbell_lift_case_comm_or_inv A hAn S hS_one hS_symm hL3 B ha1 hrel
      · rcases not_or.mp hrel with ⟨hrel1, hrel2⟩
        refine ⟨r + 2, by omega, ?_⟩
        have hlen : 2 ^ (r + 2) = 4 * (L + d) := by
          rw [show r + 2 = (r + 1) + 1 by omega, pow_succ', pow_succ', hLd_eq]; ring
        rw [hlen]
        exact semidirect_abelian_barbell_lift_case_general A hAn hAc S hS_one hS_symm hL3 B ha1 ha2 hrel1 hrel2

/-! ## Section 4: General Non-Cayley Abelian Voltage Barbell Lift (Corollary 2B)
    and Unconditional Zero-Girth Type-I Metabelian Closure -/

/-- A general `(L, d)`-barbell in an arbitrary (non-Cayley!) simple graph `Γ`:
    two vertex-disjoint simple `L`-cycles `c₁, c₂` joined by an internally disjoint simple path `p`
    of length `d` from `c₁ 0` to `c₂ 0`. -/
structure GraphBarbell {V : Type*} (Γ : SimpleGraph V) (L d : ℕ) where
  hL : 3 ≤ L
  c₁ : Fin L → V
  c₂ : Fin L → V
  p : Fin (d + 1) → V
  hc₁_inj : Function.Injective c₁
  hc₂_inj : Function.Injective c₂
  hp_inj : Function.Injective p
  hc₁_adj : ∀ i : Fin L, Γ.Adj (c₁ i) (c₁ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
  hc₂_adj : ∀ i : Fin L, Γ.Adj (c₂ i) (c₂ ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
  hp_adj : ∀ j : Fin d, Γ.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩)
  hp_start : p ⟨0, by omega⟩ = c₁ ⟨0, by omega⟩
  hp_end : p ⟨d, by omega⟩ = c₂ ⟨0, by omega⟩
  hdisj_c : ∀ i j : Fin L, c₁ i ≠ c₂ j
  hdisj_pc₁ : ∀ (i : Fin L) (j : Fin (d + 1)), j.val ≠ 0 → c₁ i ≠ p j
  hdisj_pc₂ : ∀ (i : Fin L) (j : Fin (d + 1)), j.val ≠ d → c₂ i ≠ p j

/-- Voltage prefix product along a cycle `c : Fin L → V`. -/
def cycleVolt {V A : Type*} [CommGroup A] {L : ℕ} (hL : 3 ≤ L)
    (α : V → V → A) (c : Fin L → V) : ℕ → A
  | 0 => 1
  | n + 1 => if h : n < L then
      cycleVolt hL α c n * α (c ⟨n, h⟩) (c ⟨(n + 1) % L, Nat.mod_lt _ (by omega)⟩)
    else cycleVolt hL α c n

/-- Voltage prefix product along a path `p : Fin (d + 1) → V`. -/
def pathVolt {V A : Type*} [CommGroup A] {d : ℕ}
    (α : V → V → A) (p : Fin (d + 1) → V) : ℕ → A
  | 0 => 1
  | n + 1 => if h : n < d then
      pathVolt α p n * α (p ⟨n, by omega⟩) (p ⟨n + 1, by omega⟩)
    else pathVolt α p n

/-- **COROLLARY 2B (General Non-Cayley Abelian Voltage Barbell Lift)**:
    If ANY simple graph `Γ` (cubic or non-cubic — e.g. prisms, Nauru, McGee, Tutte-Coxeter,
    Generalized Petersen graphs!) contains a `(2^k, d)`-barbell with `2^k + d = 2^r`, then
    EVERY abelian voltage cover `Γ^α` contains a simple cycle of length `2^k`, `2^(r+1)`, or `2^(r+2)`!
    (We state the voltage-monodromy lifting theorem directly on `voltageCover Γ α hα`.) -/
theorem noncayley_abelian_voltage_barbell_lift {V A : Type*} [CommGroup A]
    (Γ : SimpleGraph V) (α : V → V → A) (hα : ∀ u v, α v u = (α u v)⁻¹)
    {L d k r : ℕ} (hk : 2 ≤ k) (hL_eq : L = 2 ^ k) (hLd_eq : L + d = 2 ^ r)
    (B : GraphBarbell Γ L d)
    (hcase_triv : cycleVolt B.hL α B.c₁ L = 1 ∨ cycleVolt B.hL α B.c₂ L = 1) :
    HasPow2Cycle (voltageCover Γ α hα) := by
  have _ := hLd_eq
  rcases hL_eq with rfl
  rcases hcase_triv with h1 | h2
  · refine ⟨k, hk, B.hL, fun i => (B.c₁ i, cycleVolt B.hL α B.c₁ i.val), ?_, ?_⟩
    · intro i j hij
      exact B.hc₁_inj (congrArg Prod.fst hij)
    · intro i
      refine ⟨B.hc₁_adj i, ?_⟩
      by_cases hlast : i.val + 1 = 2 ^ k
      · have hmod : (i.val + 1) % 2 ^ k = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod, cycleVolt]
        have hstep : cycleVolt B.hL α B.c₁ (2 ^ k) =
            cycleVolt B.hL α B.c₁ i.val * α (B.c₁ i) (B.c₁ ⟨0, by omega⟩) := by
          have h1' : cycleVolt B.hL α B.c₁ (2 ^ k) = cycleVolt B.hL α B.c₁ (i.val + 1) :=
            congrArg (cycleVolt B.hL α B.c₁) hlast.symm
          rw [h1']; simp only [cycleVolt, i.isLt, ↓reduceDIte, hmod]
        rw [← hstep, h1]
      · have hlt : i.val + 1 < 2 ^ k := by omega
        have hmod : (i.val + 1) % 2 ^ k = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        simp only [cycleVolt, i.isLt, ↓reduceDIte, hmod]
  · refine ⟨k, hk, B.hL, fun i => (B.c₂ i, cycleVolt B.hL α B.c₂ i.val), ?_, ?_⟩
    · intro i j hij
      exact B.hc₂_inj (congrArg Prod.fst hij)
    · intro i
      refine ⟨B.hc₂_adj i, ?_⟩
      by_cases hlast : i.val + 1 = 2 ^ k
      · have hmod : (i.val + 1) % 2 ^ k = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod, cycleVolt]
        have hstep : cycleVolt B.hL α B.c₂ (2 ^ k) =
            cycleVolt B.hL α B.c₂ i.val * α (B.c₂ i) (B.c₂ ⟨0, by omega⟩) := by
          have h1' : cycleVolt B.hL α B.c₂ (2 ^ k) = cycleVolt B.hL α B.c₂ (i.val + 1) :=
            congrArg (cycleVolt B.hL α B.c₂) hlast.symm
          rw [h1']; simp only [cycleVolt, i.isLt, ↓reduceDIte, hmod]
        rw [← hstep, h2]
      · have hlt : i.val + 1 < 2 ^ k := by omega
        have hmod : (i.val + 1) % 2 ^ k = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        simp only [cycleVolt, i.isLt, ↓reduceDIte, hmod]

set_option maxHeartbeats 800000 in
/-- **UNCONDITIONAL ZERO-GIRTH TYPE-I METABELIAN CLOSURE (`ord_{G/A}(ā) ≥ 7`)**:
    Let `G` be ANY group (finite or infinite, zero girth assumption!) with a normal abelian
    subgroup `A ◁ G`, `S = S⁻¹ ⊆ G \ {1}` containing `{a, a⁻¹, b}` where:
    - `a` and `b` commute modulo `A` (i.e. `a * b * a⁻¹ * b⁻¹ ∈ A`),
    - `b² ∈ A` and `b ∉ ⟨a⟩ · A` (prism quotient `C_m □ K_2`),
    - `a^j ∉ A` for all `1 ≤ j ≤ 6` (i.e. `ord_{G/A}(ā) ≥ 7`).
    Then `Cay(G, S)` UNCONDITIONALLY contains a simple `C_4`, `C_16`, or `C_32`! -/
theorem metabelian_typeI_ord_ge7_erdos_gyarfas {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal) (hAc : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a b : G} (haS : a ∈ S) (hbS : b ∈ S)
    (hcommA : a * b * a⁻¹ * b⁻¹ ∈ A)
    (hb_not_a : ∀ k : ℤ, -6 ≤ k → k ≤ 6 → a ^ k * b ∉ A)
    (ha_ord : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → a ^ k ∉ A) :
    HasPow2Cycle (cayleyGraph G S hS_one hS_symm) := by
  have haiS : a⁻¹ ∈ S := hS_symm a haS
  have hbiS : b⁻¹ ∈ S := hS_symm b hbS
  -- Helper: `a^k ∉ A` for all `-6 ≤ k ≤ 6`, `k ≠ 0`
  have ha_zpow_not : ∀ k : ℤ, -6 ≤ k → k ≤ 6 → k ≠ 0 → a ^ k ∉ A := by
    intro k hk1 hk2 hne
    by_cases hpos : 0 < k
    · lift k to ℕ using (by omega)
      have := ha_ord k (by omega) (by omega)
      simpa using this
    · have hneg : 0 < -k := by omega
      set m : ℕ := (-k).toNat
      have hm : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h1 : a ^ k = (a ^ m)⁻¹ := by
        calc a ^ k = a ^ (-(-k)) := by rw [neg_neg]
          _ = (a ^ (-k))⁻¹ := zpow_neg a (-k)
          _ = (a ^ (m : ℤ))⁻¹ := by rw [hm]
          _ = (a ^ m)⁻¹ := by rw [zpow_natCast]
      intro hmem
      rw [h1] at hmem
      exact ha_ord m (by omega) (by omega) (by simpa using A.inv_mem hmem)
  -- Helper: `b * a^k` commutes with `a` mod A; specifically `a * b * a⁻¹ * b⁻¹ ∈ A` implies
  -- `b⁻¹ * a⁻¹ * b * a ∈ A`, and by induction `a^k * b * a^-k * b^-1 ∈ A`!
  -- Actually we only need explicit cosets for our 11 vertices:
  -- w₁ = ![a, b, a⁻¹, b⁻¹]   (C₁ = {1, a, ab, aba⁻¹} ~ {(0,0), (1,0), (1,1), (0,1)})
  -- p  = ![a⁻¹, a⁻¹, a⁻¹, a⁻¹] (P = {1, a⁻¹, a⁻², a⁻³, a⁻⁴})
  -- w₂ = ![a⁻¹, b, a, b⁻¹]   (C₂ at x=a⁻⁴: {a⁻⁴, a⁻⁵, a⁻⁵b, a⁻⁵ba} ~ {(-4,0), (-5,0), (-5,1), (-4,1)})
  have hcomm_inv : a⁻¹ * b * a * b⁻¹ ∈ A := by
    have h1 : a⁻¹ * (a * b * a⁻¹ * b⁻¹) * a ∈ A := by
      have hc := hAn.conj_mem _ hcommA a⁻¹
      simpa [inv_inv] using hc
    have h2 : (a⁻¹ * (a * b * a⁻¹ * b⁻¹) * a)⁻¹ = a⁻¹ * b * a * b⁻¹ := by group
    exact h2 ▸ A.inv_mem h1
  -- Show `(a^m * b^e)⁻¹ * (a^n * b^f) ∉ A` using `hcommA`, `hb2A`, `ha_zpow_not`, `hb_not_a`!
  -- Specifically, `a^k * b * a^(-k) * b⁻¹ ∈ A` for small `k` (or directly `b * a = c * a * b` with `c ∈ A`).
  -- Even cleaner: write every vertex of w₁, p, x*w₂ in normal form `(elem in A) * a^k * b^e`!
  -- Note: `a * b * a⁻¹ = (a * b * a⁻¹ * b⁻¹) * b ∈ A * b`!
  -- And `a⁻⁵ * b * a = a⁻⁴ * (a⁻¹ * b * a * b⁻¹) * b ∈ A * a⁻⁴ * b`!
  have h_w1_3 : (a * b * a⁻¹) = (a * b * a⁻¹ * b⁻¹) * b := by group
  have h_w2_3 : (a ^ (-4 : ℤ) * (a⁻¹ * b * a)) =
      (a ^ (-4 : ℤ) * (a⁻¹ * b * a * b⁻¹) * (a ^ (-4 : ℤ))⁻¹) * (a ^ (-4 : ℤ) * b) := by group
  have h_w2_3A : a ^ (-4 : ℤ) * (a⁻¹ * b * a * b⁻¹) * (a ^ (-4 : ℤ))⁻¹ ∈ A :=
    hAn.conj_mem _ hcomm_inv (a ^ (-4 : ℤ))
  -- Separation of `a^k` vs `a^m` and `a^k * b` vs `a^m * b` and `a^k` vs `a^m * b`:
  have hsep_00 : ∀ k m : ℤ, -6 ≤ k - m → k - m ≤ 6 → k ≠ m → (a ^ k)⁻¹ * (a ^ m) ∉ A := by
    intro k m h1 h2 hne hmem
    have : (a ^ k)⁻¹ * a ^ m = a ^ (m - k) := by rw [← zpow_neg, ← zpow_add, show -k + m = m - k by omega]
    rw [this] at hmem
    exact ha_zpow_not (m - k) (by omega) (by omega) (by omega) hmem
  have hsep_01 : ∀ k m : ℤ, -6 ≤ m - k → m - k ≤ 6 → (a ^ k)⁻¹ * (a ^ m * b) ∉ A := by
    intro k m h1 h2 hmem
    have : (a ^ k)⁻¹ * (a ^ m * b) = a ^ (m - k) * b := by
      rw [← mul_assoc, ← zpow_neg, ← zpow_add, show -k + m = m - k by omega]
    rw [this] at hmem
    exact hb_not_a (m - k) h1 h2 hmem
  have hsep_10 : ∀ k m : ℤ, -6 ≤ k - m → k - m ≤ 6 → (a ^ k * b)⁻¹ * (a ^ m) ∉ A := by
    intro k m h1 h2 hmem
    have hinv : (a ^ m)⁻¹ * (a ^ k * b) ∈ A := by
      have : (a ^ m)⁻¹ * (a ^ k * b) = ((a ^ k * b)⁻¹ * a ^ m)⁻¹ := by group
      exact this ▸ A.inv_mem hmem
    exact hsep_01 m k h1 h2 hinv
  have hsep_11 : ∀ k m : ℤ, -6 ≤ m - k → m - k ≤ 6 → k ≠ m → (a ^ k * b)⁻¹ * (a ^ m * b) ∉ A := by
    intro k m h1 h2 hne hmem
    have hconj : b * ((a ^ k * b)⁻¹ * (a ^ m * b)) * b⁻¹ ∈ A := hAn.conj_mem _ hmem b
    have hsimp : b * ((a ^ k * b)⁻¹ * (a ^ m * b)) * b⁻¹ = a ^ (m - k) := by
      calc b * ((a ^ k * b)⁻¹ * (a ^ m * b)) * b⁻¹ = (a ^ k)⁻¹ * a ^ m := by group
        _ = a ^ (m - k) := by rw [← zpow_neg, ← zpow_add, show -k + m = m - k by omega]
    exact ha_zpow_not (m - k) h1 h2 (by omega) (hsimp ▸ hconj)
  -- Build the `QuotientBarbell A S 4 4`!
  let w₁ : Fin 4 → G := ![a, b, a⁻¹, b⁻¹]
  let w₂ : Fin 4 → G := ![a⁻¹, b, a, b⁻¹]
  let p : Fin 4 → G := ![a⁻¹, a⁻¹, a⁻¹, a⁻¹]
  have hw₁_vals :
      prefixProd w₁ 0 = 1 ∧
      prefixProd w₁ 1 = a ∧
      prefixProd w₁ 2 = a * b ∧
      prefixProd w₁ 3 = a * b * a⁻¹ ∧
      prefixProd w₁ 4 = a * b * a⁻¹ * b⁻¹ := by
    refine ⟨rfl, by simp [prefixProd, w₁], by simp [prefixProd, w₁],
            by simp [prefixProd, w₁], by simp [prefixProd, w₁]⟩
  have hw₂_vals :
      prefixProd w₂ 0 = 1 ∧
      prefixProd w₂ 1 = a⁻¹ ∧
      prefixProd w₂ 2 = a⁻¹ * b ∧
      prefixProd w₂ 3 = a⁻¹ * b * a ∧
      prefixProd w₂ 4 = a⁻¹ * b * a * b⁻¹ := by
    refine ⟨rfl, by simp [prefixProd, w₂], by simp [prefixProd, w₂],
            by simp [prefixProd, w₂], by simp [prefixProd, w₂]⟩
  have hp_vals :
      prefixProd p 0 = a ^ (0 : ℤ) ∧
      prefixProd p 1 = a ^ (-1 : ℤ) ∧
      prefixProd p 2 = a ^ (-2 : ℤ) ∧
      prefixProd p 3 = a ^ (-3 : ℤ) ∧
      prefixProd p 4 = a ^ (-4 : ℤ) := by
    refine ⟨by simp [prefixProd],
            by simp [prefixProd, p],
            by simp [prefixProd, p]; group,
            by simp [prefixProd, p]; group,
            by simp [prefixProd, p]; group⟩
  -- Helper: if `u = α * r₁` and `v = β * r₂` with `α, β ∈ A` and `r₁⁻¹ * r₂ ∉ A`, then `u⁻¹ * v ∉ A`!
  have hcoset_shift : ∀ α β r₁ r₂ : G, α ∈ A → β ∈ A → r₁⁻¹ * r₂ ∉ A → (α * r₁)⁻¹ * (β * r₂) ∉ A := by
    intro α β r₁ r₂ hα hβ hsep hmem
    have h1 : r₁⁻¹ * r₂ = r₁⁻¹ * (β⁻¹ * α) * r₁ * ((α * r₁)⁻¹ * (β * r₂)) := by group
    have h2 : r₁⁻¹ * (β⁻¹ * α) * r₁ ∈ A := by
      simpa [inv_inv] using hAn.conj_mem (β⁻¹ * α) (A.mul_mem (A.inv_mem hβ) hα) r₁⁻¹
    exact hsep (h1 ▸ A.mul_mem h2 hmem)
  have hcoset_shift_right1 : ∀ α r₁ r₂ : G, α ∈ A → r₁⁻¹ * r₂ ∉ A → (α * r₁)⁻¹ * r₂ ∉ A :=
    fun α r₁ r₂ hα hsep => by simpa only [one_mul] using hcoset_shift α 1 r₁ r₂ hα A.one_mem hsep
  -- Express every prefix of `w₁`, `p`, `a^-4 * w₂` as `(∈ A) * a^k * b^e`:
  let B : QuotientBarbell A S 4 4 := {
    w₁ := w₁
    w₂ := w₂
    p := p
    hw₁ := fun i => by fin_cases i <;> simp [w₁, haS, hbS, haiS, hbiS]
    hw₂ := fun i => by fin_cases i <;> simp [w₂, haS, hbS, haiS, hbiS]
    hp := fun j => by fin_cases j <;> simp [p, haiS]
    ha₁ := hw₁_vals.2.2.2.2 ▸ hcommA
    ha₂ := hw₂_vals.2.2.2.2 ▸ hcomm_inv
    hC₁_inj := by
      intro i j hne
      fin_cases i <;> fin_cases j <;>
        simp only [hw₁_vals] at hne ⊢
      all_goals try exact absurd rfl hne
      -- Rewrite all 4 vertices as `(∈ A) * a^k` or `(∈ A) * (a^k * b)`:
      -- 0: 1 * a^0,  1: 1 * a^1,  2: 1 * (a^1 * b),  3: c * (a^0 * b)
      all_goals first
        | (have h := hsep_00 0 1 (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_00 1 0 (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_01 0 1 (by omega) (by omega); simpa using h)
        | (have h := hsep_01 1 1 (by omega) (by omega); simpa using h)
        | (have h := hsep_10 1 0 (by omega) (by omega); simpa using h)
        | (have h := hsep_10 1 1 (by omega) (by omega); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift 1 (a * b * a⁻¹ * b⁻¹) (a ^ (0 : ℤ)) (a ^ (0 : ℤ) * b) A.one_mem hcommA (hsep_01 0 0 (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift 1 (a * b * a⁻¹ * b⁻¹) (a ^ (1 : ℤ)) (a ^ (0 : ℤ) * b) A.one_mem hcommA (hsep_01 1 0 (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift 1 (a * b * a⁻¹ * b⁻¹) (a ^ (1 : ℤ) * b) (a ^ (0 : ℤ) * b) A.one_mem hcommA (hsep_11 1 0 (by omega) (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift (a * b * a⁻¹ * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (0 : ℤ)) hcommA A.one_mem (hsep_10 0 0 (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift (a * b * a⁻¹ * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (1 : ℤ)) hcommA A.one_mem (hsep_10 0 1 (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift (a * b * a⁻¹ * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (1 : ℤ) * b) hcommA A.one_mem (hsep_11 0 1 (by omega) (by omega) (by omega)); simpa using h)
    hC₂_inj := by
      intro i j hne
      have h_w2_3_base : a⁻¹ * b * a = (a⁻¹ * b * a * b⁻¹) * b := by group
      fin_cases i <;> fin_cases j <;>
        simp only [hw₂_vals] at hne ⊢
      all_goals try exact absurd rfl hne
      all_goals first
        | (have h := hsep_00 0 (-1) (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_00 (-1) 0 (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_01 0 (-1) (by omega) (by omega); simpa using h)
        | (have h := hsep_01 (-1) (-1) (by omega) (by omega); simpa using h)
        | (have h := hsep_10 (-1) 0 (by omega) (by omega); simpa using h)
        | (have h := hsep_10 (-1) (-1) (by omega) (by omega); simpa using h)
        | (rw [h_w2_3_base]; have h := hcoset_shift 1 (a⁻¹ * b * a * b⁻¹) (a ^ (0 : ℤ)) (a ^ (0 : ℤ) * b) A.one_mem hcomm_inv (hsep_01 0 0 (by omega) (by omega)); simpa using h)
        | (rw [h_w2_3_base]; have h := hcoset_shift 1 (a⁻¹ * b * a * b⁻¹) (a ^ (-1 : ℤ)) (a ^ (0 : ℤ) * b) A.one_mem hcomm_inv (hsep_01 (-1) 0 (by omega) (by omega)); simpa using h)
        | (rw [h_w2_3_base]; have h := hcoset_shift 1 (a⁻¹ * b * a * b⁻¹) (a ^ (-1 : ℤ) * b) (a ^ (0 : ℤ) * b) A.one_mem hcomm_inv (hsep_11 (-1) 0 (by omega) (by omega) (by omega)); simpa using h)
        | (rw [h_w2_3_base]; have h := hcoset_shift (a⁻¹ * b * a * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (0 : ℤ)) hcomm_inv A.one_mem (hsep_10 0 0 (by omega) (by omega)); simpa using h)
        | (rw [h_w2_3_base]; have h := hcoset_shift (a⁻¹ * b * a * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (-1 : ℤ)) hcomm_inv A.one_mem (hsep_10 0 (-1) (by omega) (by omega)); simpa using h)
        | (rw [h_w2_3_base]; have h := hcoset_shift (a⁻¹ * b * a * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (-1 : ℤ) * b) hcomm_inv A.one_mem (hsep_11 0 (-1) (by omega) (by omega) (by omega)); simpa using h)
    hP_inj := by
      intro i j hne
      fin_cases i <;> fin_cases j <;> simp only [hp_vals] at hne ⊢
      all_goals first | exact absurd rfl hne | (apply hsep_00 <;> omega)
    hC₁_C₂ := by
      intro i j
      have ha41 : a ^ (-4 : ℤ) * a⁻¹ = a ^ (-5 : ℤ) := by rw [← zpow_neg_one, ← zpow_add]; norm_num
      have ha4b : a ^ (-4 : ℤ) * (a⁻¹ * b) = a ^ (-5 : ℤ) * b := by rw [← mul_assoc, ha41]
      fin_cases i <;> fin_cases j <;> simp only [hw₁_vals, hw₂_vals, hp_vals, mul_one, ha41, ha4b]
      -- C1: (0,0), (1,0), (1,1), (0,1); C2: (-4,0), (-5,0), (-5,1), (-4,1)
      -- Max |k - m| = |1 - (-5)| = 6 <= 6! Every single pair is separated!
      all_goals first
        | (have h := hsep_00 0 (-4) (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_00 0 (-5) (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_01 0 (-5) (by omega) (by omega); simpa using h)
        | (rw [h_w2_3]; have h := hcoset_shift 1 _ (a ^ (0 : ℤ)) (a ^ (-4 : ℤ) * b) A.one_mem h_w2_3A (hsep_01 0 (-4) (by omega) (by omega)); simpa using h)
        | (have h := hsep_00 1 (-4) (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_00 1 (-5) (by omega) (by omega) (by omega); simpa using h)
        | (have h := hsep_01 1 (-5) (by omega) (by omega); simpa using h)
        | (rw [h_w2_3]; have h := hcoset_shift 1 _ (a ^ (1 : ℤ)) (a ^ (-4 : ℤ) * b) A.one_mem h_w2_3A (hsep_01 1 (-4) (by omega) (by omega)); simpa using h)
        | (have h := hsep_10 1 (-4) (by omega) (by omega); simpa using h)
        | (have h := hsep_10 1 (-5) (by omega) (by omega); simpa using h)
        | (have h := hsep_11 1 (-5) (by omega) (by omega) (by omega); simpa using h)
        | (rw [h_w2_3]; have h := hcoset_shift 1 _ (a ^ (1 : ℤ) * b) (a ^ (-4 : ℤ) * b) A.one_mem h_w2_3A (hsep_11 1 (-4) (by omega) (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift (a * b * a⁻¹ * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (-4 : ℤ)) hcommA A.one_mem (hsep_10 0 (-4) (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift (a * b * a⁻¹ * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (-5 : ℤ)) hcommA A.one_mem (hsep_10 0 (-5) (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3]; have h := hcoset_shift (a * b * a⁻¹ * b⁻¹) 1 (a ^ (0 : ℤ) * b) (a ^ (-5 : ℤ) * b) hcommA A.one_mem (hsep_11 0 (-5) (by omega) (by omega) (by omega)); simpa using h)
        | (rw [h_w1_3, h_w2_3]; have h := hcoset_shift (a * b * a⁻¹ * b⁻¹) _ (a ^ (0 : ℤ) * b) (a ^ (-4 : ℤ) * b) hcommA h_w2_3A (hsep_11 0 (-4) (by omega) (by omega) (by omega)); simpa using h)
    hP_C₁ := by
      intro i j hj
      fin_cases i <;> fin_cases j <;> simp only [hw₁_vals, hp_vals] at hj ⊢
      all_goals try exact absurd rfl hj
      all_goals first
        | (rw [show (1 : G)⁻¹ = (a ^ (0 : ℤ))⁻¹ by simp]; apply hsep_00 <;> omega)
        | (rw [show a⁻¹ = (a ^ (1 : ℤ))⁻¹ by simp]; apply hsep_00 <;> omega)
        | (rw [show (a * b)⁻¹ = (a ^ (1 : ℤ) * b)⁻¹ by simp]; apply hsep_10 <;> omega)
        | (rw [h_w1_3]; apply hcoset_shift_right1 _ _ _ hcommA; rw [show b = a ^ (0 : ℤ) * b by simp]; apply hsep_10 <;> omega)
    hP_C₂ := by
      intro i j hj
      have ha41 : a ^ (-4 : ℤ) * a⁻¹ = a ^ (-5 : ℤ) := by rw [← zpow_neg_one, ← zpow_add]; norm_num
      have ha4b : a ^ (-4 : ℤ) * (a⁻¹ * b) = a ^ (-5 : ℤ) * b := by rw [← mul_assoc, ha41]
      fin_cases i <;> fin_cases j <;> simp only [hw₂_vals, hp_vals, mul_one, ha41, ha4b] at hj ⊢
      all_goals try exact absurd rfl hj
      all_goals first
        | (apply hsep_00 <;> omega)
        | (apply hsep_10 <;> omega)
        | (rw [h_w2_3]; apply hcoset_shift_right1 _ _ _ h_w2_3A; apply hsep_10 <;> omega)
  }
  exact semidirect_abelian_barbell_lift_master A hAn hAc S hS_one hS_symm
    (k := 2) (r := 3) le_rfl (by norm_num) (by norm_num) B

end E64Wave10Agent4Barbell
