import Wave9Agent3Core

/-!
# Wave 9 Free Agent #3 — Unconditional All-Order Metabelian Cayley Graph Closure

Pillar 1 unconditional all-order (`unbounded-n`, finite OR infinite `[Group G]`) theorems strictly
extending Burkhart (Nov 2026, `arXiv:2611.05060`) to even-order, infinite, and cubic metabelian
Cayley graphs:

- **Theorem 2 (`metabelian_cayley_two_noninvol_hasPower`)** — **Case 3**:
  For ANY metabelian group `G` (finite or infinite) and ANY symmetric `S ⊆ G \ {1}` containing two
  distinct non-involution inverse pairs `{a, a⁻¹, b, b⁻¹}`, `CayleyGraph G S` unconditionally
  contains a simple `C₄`, `C₈`, or `C₁₆` (`HasPower`).
- **Theorem 3 (`metabelian_cayley_three_invol_hasPower`)** — **Case 1**:
  For ANY metabelian group `G` (finite or infinite) and ANY symmetric `S ⊆ G \ {1}` containing
  three pairwise-distinct involutions `{a, b, c}`, `CayleyGraph G S` unconditionally contains a
  simple `C₄`, `C₈`, or `C₁₆` (`HasPower`).
- **Theorem 4 (`metabelian_cayley_case2_invol_comm_hasPower`)** — **Case 2a (`a ∈ G'`)**:
  For ANY group `G` and `{a, b, b⁻¹} ⊆ S` (`a² = 1`, `b² ≠ 1`) with `a * (b*a*b⁻¹) = (b*a*b⁻¹) * a`
  (automatic whenever `a` is a commutator in a metabelian group), `CayleyGraph G S` unconditionally
  contains a simple `C₄` or `C₈`.
- **Theorem 5 (`metabelian_cayley_case2_ab_comm_girth9_hasPower`)** — **Case 2b (`a*b² = b²*a`)**:
  For ANY group `G` and `{a, b, b⁻¹} ⊆ S` (`a² = 1`, `b² ≠ 1`) with `a * b² = b² * a` (automatic
  whenever `a*b` is a commutator in a metabelian group) and `GirthGe 9`, `CayleyGraph G S`
  unconditionally contains a simple `C₁₆`.
- **Theorem 6 (`metabelian_cayley_case2_girth17_hasPower`)** — **Case 2c (Cubic Girth ≥ 17)**:
  For ANY metabelian group `G` and `{a, b, b⁻¹} ⊆ S` (`a² = 1`, `b² ≠ 1`) with `GirthGe 17`,
  `CayleyGraph G S` unconditionally contains a simple `C₃₂`.
- **Theorem 7 (`metabelian_cayley_case3_or_case1_hasPower`)**:
  Unified corollary combining Case 3 and Case 1.

Zero `sorry`, zero `native_decide`, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace E64Wave9Agent3
open SimpleGraph

set_option maxHeartbeats 1200000

/-! ### General Cyclic-Subword Extraction Engine -/

/-- Cyclic subword of `ws` of length `d` starting at index `i`. -/
def cyclicSub {G : Type*} (ws : List G) (i d : ℕ) : List G :=
  ((ws ++ ws).drop i).take d

/-- If `ws` has `ws.prod = 1` and `(prefixProds 1 ws).tail` is NOT `Nodup`, then there is a cyclic
subword of length `d ∈ [1, ws.length / 2]` starting at some `i < ws.length` with product `1`. -/
lemma exists_cyclicSub_prod_one {G : Type*} [Group G] (ws : List G) (hprod : ws.prod = 1)
    (hnot : ¬ (prefixProds (1 : G) ws).tail.Nodup) :
    ∃ (d i : ℕ), 1 ≤ d ∧ d ≤ ws.length / 2 ∧ i < ws.length ∧ (cyclicSub ws i d).prod = 1 := by
  have hpref_get : ∀ (g : G) (l : List G) (k : ℕ) (hk : k ≤ l.length),
      (prefixProds g l)[k]'(by rw [prefixProds_length]; omega) = g * (l.take k).prod := by
    intro g l
    induction l generalizing g with
    | nil =>
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0; simp [prefixProds]
    | cons s ts ih =>
      intro k hk
      cases k with
      | zero => simp [prefixProds]
      | succ k' =>
        simp only [prefixProds, List.getElem_cons_succ, List.take_succ_cons, List.prod_cons]
        rw [ih (g * s) k' (by simpa using hk)]
        group
  rw [List.nodup_iff_injective_getElem] at hnot
  push Not at hnot
  rcases hnot with ⟨i, j, hi, hj, heq, hne⟩
  have hlen_tail : (prefixProds (1 : G) ws).tail.length = ws.length := by
    rw [List.length_tail, prefixProds_length]; omega
  wlog hij : i < j generalizing i j
  · exact this j i hj hi heq.symm hne.symm (by omega)
  have hpi : (prefixProds (1 : G) ws).tail[i]'hi = (ws.take (i + 1)).prod := by
    have hget : (prefixProds (1 : G) ws).tail[i]'hi =
        (prefixProds (1 : G) ws)[i + 1]'(by rw [prefixProds_length]; omega) := by
      cases hpl : prefixProds (1 : G) ws with
      | nil => simp [prefixProds] at hpl
      | cons _ _ => simp
    rw [hget, hpref_get 1 ws (i + 1) (by omega), one_mul]
  have hpj : (prefixProds (1 : G) ws).tail[j]'hj = (ws.take (j + 1)).prod := by
    have hget : (prefixProds (1 : G) ws).tail[j]'hj =
        (prefixProds (1 : G) ws)[j + 1]'(by rw [prefixProds_length]; omega) := by
      cases hpl : prefixProds (1 : G) ws with
      | nil => simp [prefixProds] at hpl
      | cons _ _ => simp
    rw [hget, hpref_get 1 ws (j + 1) (by omega), one_mul]
  rw [hpi, hpj] at heq
  by_cases hhalf : j - i ≤ ws.length / 2
  · refine ⟨j - i, i + 1, by omega, hhalf, by omega, ?_⟩
    have hsub : cyclicSub ws (i + 1) (j - i) = (ws.drop (i + 1)).take (j - i) := by
      simp only [cyclicSub, List.drop_append_of_le_length (show i + 1 ≤ ws.length by omega)]
      rw [List.take_append_of_le_length (by simp; omega)]
    rw [hsub]
    have hsplit : ws.take (j + 1) = ws.take (i + 1) ++ (ws.drop (i + 1)).take (j - i) := by
      rw [← List.take_append_drop (i + 1) (ws.take (j + 1))]
      congr 1
      · rw [List.take_take, Nat.min_eq_left (by omega)]
      · rw [List.drop_take]; congr 1; omega
    rw [hsplit, List.prod_append] at heq
    exact (mul_left_cancel (by simpa using heq)).symm
  · refine ⟨ws.length - (j - i), (j + 1) % ws.length, by omega, by omega,
      Nat.mod_lt _ (by omega), ?_⟩
    have hsub : cyclicSub ws ((j + 1) % ws.length) (ws.length - (j - i)) =
        ws.drop (j + 1) ++ ws.take (i + 1) := by
      by_cases hj1 : j + 1 < ws.length
      · rw [Nat.mod_eq_of_lt hj1]
        simp only [cyclicSub, List.drop_append_of_le_length (show j + 1 ≤ ws.length by omega)]
        rw [List.take_append]
        have hlen_d : (ws.drop (j + 1)).length = ws.length - (j + 1) := by simp
        have htake_d : (ws.drop (j + 1)).take (ws.length - (j - i)) = ws.drop (j + 1) :=
          List.take_of_length_le (by omega)
        rw [htake_d, hlen_d]
        congr 1
        congr 1
        omega
      · have hj_eq : j + 1 = ws.length := by omega
        rw [hj_eq, Nat.mod_self]
        simp only [cyclicSub, List.drop_zero, List.drop_eq_nil_of_le (le_refl _), List.nil_append]
        rw [List.take_append_of_le_length (by omega)]
        congr 1; omega
    rw [hsub, List.prod_append]
    have h1 : (ws.take (j + 1)).prod * (ws.drop (j + 1)).prod = 1 := by
      rw [← List.prod_append, List.take_append_drop, hprod]
    rw [← heq] at h1
    have h2 := congrArg (fun x => (ws.take (i + 1)).prod⁻¹ * x * (ws.take (i + 1)).prod) h1
    simpa [mul_assoc] using h2

/-- If `¬ HasPower` and `ws` has length `2^k` (`k ≥ 2`) in `S` with `ws.prod = 1`, then some
cyclic subword of length `d ∈ [1, 2^(k-1)]` has product `1`. -/
lemma exists_cyclicSub_of_not_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    (k : ℕ) (hk : 2 ≤ k) (ws : List G) (hws : ∀ s ∈ ws, s ∈ S)
    (hlen : ws.length = 2 ^ k) (hprod : ws.prod = 1) :
    ∃ (d i : ℕ), 1 ≤ d ∧ d ≤ ws.length / 2 ∧ i < ws.length ∧ (cyclicSub ws i d).prod = 1 := by
  apply exists_cyclicSub_prod_one ws hprod
  intro hnd
  exact hno (hasPower_of_word hS_symm hS_one k hk ws hws hlen hprod hnd)

/-- Direct contradiction helper for a 4-cycle word when `¬ HasPower`. -/
lemma false_of_c4_word {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {s1 s2 s3 s4 : G} (h1 : s1 ∈ S) (h2 : s2 ∈ S) (h3 : s3 ∈ S) (h4 : s4 ∈ S)
    (hprod : s1 * s2 * s3 * s4 = 1) (h12 : s1 * s2 ≠ 1) (h23 : s2 * s3 ≠ 1) : False :=
  hno (hasPower_of_c4_word hS_symm hS_one h1 h2 h3 h4 hprod h12 h23)

/-! ### Pillar 1, Case 2a (`a² = 1`, `b² ≠ 1`, `a` commutes with `b * a * b⁻¹`) -/

/-- Theorem 4 (Unconditional All-Order Case 2a Closure):
For ANY group `G` (finite or infinite) and `{a, b, b⁻¹} ⊆ S` with `a² = 1`, `b² ≠ 1`, `a ≠ b`,
`a ≠ b⁻¹`, if `a` commutes with `b * a * b⁻¹` (which holds automatically whenever `a ∈ G'` in a
metabelian group), then `CayleyGraph G S` unconditionally contains a simple `C₄` or `C₈`. -/
theorem metabelian_cayley_case2_invol_comm_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hcomm : a * (b * a * b⁻¹) = (b * a * b⁻¹) * a) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  by_contra hno
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have ha1 : a ≠ 1 := fun h => hS_one (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hB1 : b⁻¹ ≠ 1 := fun h => hS_one (h ▸ hB)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hba1 : b * a ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_right h)
  have haB1 : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  let ws : List G := [a, b, a, b⁻¹, a, b, a, b⁻¹]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    simp only [ws, List.prod_cons, List.prod_nil, mul_one]
    have h1 : a * (b * a * b⁻¹) * (a * (b * a * b⁻¹)) = 1 := by
      calc a * (b * a * b⁻¹) * (a * (b * a * b⁻¹))
          = (b * a * b⁻¹) * a * (a * (b * a * b⁻¹)) := by rw [hcomm]
        _ = (b * a * b⁻¹) * (a * a) * (b * a * b⁻¹) := by group
        _ = (b * a * b⁻¹) * (b * a * b⁻¹) := by rw [ha2, mul_one]
        _ = b * (a * a) * b⁻¹ := by group
        _ = 1 := by rw [ha2]; group
    simpa [mul_assoc] using h1
  obtain ⟨d, i, hd1, hd4, hi, hsub⟩ :=
    exists_cyclicSub_of_not_hasPower hS_symm hS_one hno 3 (by omega) ws hws rfl hprod
  simp only [ws, List.length_cons, List.length_nil] at hd4 hi
  interval_cases d
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact ha1 hsub | exact hb1 hsub | exact hB1 hsub
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact hab1 hsub | exact hba1 hsub | exact haB1 hsub | exact hBa1 hsub
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    all_goals
      first
      | exact hb1 (by have := congrArg (fun x => a * x * a) hsub; simp [mul_assoc, ha2] at this; exact this)
      | exact ha1 (by have := congrArg (fun x => b⁻¹ * x * b) hsub; simp [mul_assoc] at this; exact this)
      | exact hB1 (by have := congrArg (fun x => a * x * a) hsub; simp [mul_assoc, ha2] at this; exact this)
      | exact ha1 (by have := congrArg (fun x => b * x * b⁻¹) hsub; simp [mul_assoc] at this; exact this)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact false_of_c4_word hS_symm hS_one hno ha hb ha hB (by simpa [mul_assoc] using hsub) hab1 hba1
    · exact false_of_c4_word hS_symm hS_one hno hb ha hB ha (by simpa [mul_assoc] using hsub) hba1 haB1
    · exact false_of_c4_word hS_symm hS_one hno ha hB ha hb (by simpa [mul_assoc] using hsub) haB1 hBa1
    · exact false_of_c4_word hS_symm hS_one hno hB ha hb ha (by simpa [mul_assoc] using hsub) hBa1 hab1
    · exact false_of_c4_word hS_symm hS_one hno ha hb ha hB (by simpa [mul_assoc] using hsub) hab1 hba1
    · exact false_of_c4_word hS_symm hS_one hno hb ha hB ha (by simpa [mul_assoc] using hsub) hba1 haB1
    · exact false_of_c4_word hS_symm hS_one hno ha hB ha hb (by simpa [mul_assoc] using hsub) haB1 hBa1
    · exact false_of_c4_word hS_symm hS_one hno hB ha hb ha (by simpa [mul_assoc] using hsub) hBa1 hab1

/-- Corollary: If `a = gcomm x y` in a metabelian group, then `a` commutes with `b * a * b⁻¹`,
so Case 2a unconditionally yields `HasPower`. -/
theorem metabelian_cayley_case2_invol_is_comm_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) {a b x y : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (ha_comm : a = gcomm x y) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  apply metabelian_cayley_case2_invol_comm_hasPower hS_symm hS_one ha hb ha2 hb2 hab hab'
  rw [ha_comm, conj_gcomm]
  exact hM x y (b * x * b⁻¹) (b * y * b⁻¹)

/-! ### Pillar 1, Case 2b (`a * b² = b² * a`, Girth ≥ 9) & Case 2c (Metabelian, Girth ≥ 17) -/

/-- Theorem 5 (All-Order Case 2b Closure at Girth ≥ 9):
For ANY group `G` (finite or infinite) and `{a, b, b⁻¹} ⊆ S` (`a² = 1`, `b² ≠ 1`, `a ≠ b`, `a ≠ b⁻¹`)
with `a * b² = b² * a` (which holds whenever `a * b` is a commutator in a metabelian group), if
`GirthGe (CayleyGraph G S) 9`, then `CayleyGraph G S` contains a simple `C₁₆`. -/
theorem metabelian_cayley_case2_ab_comm_girth9_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hab2 : a * (b * b) = (b * b) * a)
    (hgirth : GirthGe (CayleyGraph G S hS_symm hS_one) 9) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hB2 : b⁻¹ * b⁻¹ ≠ 1 := fun h => hb2 (by
    have := congrArg (fun x => b * b * x) h; simpa [mul_assoc] using this.symm)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hba1 : b * a ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_right h)
  have haB1 : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  let ws : List G := [a, b, a, b, a, b, b, a, b, a, b⁻¹, b⁻¹, b⁻¹, a, b⁻¹, b⁻¹]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    have hxy : (a * b) * (b * a) = (b * a) * (a * b) := by
      calc (a * b) * (b * a) = a * (b * b) * a := by group
        _ = (b * b) * (a * a) := by rw [hab2]; group
        _ = b * b := by rw [ha2, mul_one]
        _ = b * (a * a) * b := by rw [ha2, mul_one]
        _ = (b * a) * (a * b) := by group
    have hinv_xy : (b⁻¹ * a) * (a * b⁻¹) = b⁻¹ * b⁻¹ := by
      calc (b⁻¹ * a) * (a * b⁻¹) = b⁻¹ * (a * a) * b⁻¹ := by group
        _ = b⁻¹ * b⁻¹ := by rw [ha2, mul_one]
    have hba_inv : (a * b)⁻¹ = b⁻¹ * a := by
      apply inv_eq_of_mul_eq_one_right
      calc (a * b) * (b⁻¹ * a) = a * (b * b⁻¹) * a := by group
        _ = a * a := by simp
        _ = 1 := ha2
    have hab_inv : (b * a)⁻¹ = a * b⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      calc (b * a) * (a * b⁻¹) = b * (a * a) * b⁻¹ := by group
        _ = b * b⁻¹ := by rw [ha2, mul_one]
        _ = 1 := by group
    let x := a * b
    let y := b * a
    have hx_inv : x⁻¹ = b⁻¹ * a := hba_inv
    have hy_inv : y⁻¹ = a * b⁻¹ := hab_inv
    have hcomm : x * y = y * x := hxy
    have hcomm_inv : x⁻¹ * y⁻¹ = y⁻¹ * x⁻¹ := by
      have := congrArg Inv.inv hcomm
      simpa [mul_inv_rev] using this.symm
    have hgoal : x * x * x * y * y * (x⁻¹ * y⁻¹) * x⁻¹ * (x⁻¹ * y⁻¹) = 1 := by
      have h1 : y * x⁻¹ = x⁻¹ * y := by
        calc y * x⁻¹ = x⁻¹ * (x * y) * x⁻¹ := by group
          _ = x⁻¹ * (y * x) * x⁻¹ := by rw [hcomm]
          _ = x⁻¹ * y := by group
      calc x * x * x * y * y * (x⁻¹ * y⁻¹) * x⁻¹ * (x⁻¹ * y⁻¹)
          = x * x * x * y * y * (y⁻¹ * x⁻¹) * x⁻¹ * (y⁻¹ * x⁻¹) := by rw [hcomm_inv]
        _ = x * x * x * (y * x⁻¹) * x⁻¹ * y⁻¹ * x⁻¹ := by group
        _ = x * x * x * (x⁻¹ * y) * x⁻¹ * y⁻¹ * x⁻¹ := by rw [h1]
        _ = x * x * (y * x⁻¹) * y⁻¹ * x⁻¹ := by group
        _ = x * x * (x⁻¹ * y) * y⁻¹ * x⁻¹ := by rw [h1]
        _ = 1 := by group
    have hrew : ws.prod = x * x * x * y * y * (x⁻¹ * y⁻¹) * x⁻¹ * (x⁻¹ * y⁻¹) := by
      simp only [ws, List.prod_cons, List.prod_nil, mul_one, x, y, hx_inv, hy_inv]
      rw [hinv_xy]
      group
    rw [hrew, hgoal]
  have hred : ∀ (i : ℕ) (hi : i < ws.length),
      ws[i] * ws[(i + 1) % ws.length]'(Nat.mod_lt _ (by omega)) ≠ 1 := by
    intro i hi
    simp only [ws, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i <;>
      first | exact hab1 | exact hba1 | exact hb2 | exact hBa1 | exact hB2 | exact haB1
  obtain ⟨c, hc, hcl⟩ := simple_cycle_of_word_of_girth hS_symm hS_one ws hws (by decide) hprod hred
    (by simpa [ws] using hgirth)
  exact ⟨4, 1, c, by omega, hc, by simpa [ws] using hcl⟩

/-- Theorem 6 (All-Order Cubic Metabelian Closure at Girth ≥ 17 — Simple `C₃₂`):
For ANY metabelian group `G` (finite or infinite) and `{a, b, b⁻¹} ⊆ S` (`a² = 1`, `b² ≠ 1`,
`a ≠ b`, `a ≠ b⁻¹`) with `GirthGe (CayleyGraph G S) 17`, the cyclically reduced commutator word
`W₃₂ = u * v * u⁻¹ * v⁻¹` (`u = [a,b] * (b*[b,a]*b⁻¹) ∈ G'`, `v = b⁻¹ * [a, b⁻²] * b ∈ G'`)
unconditionally yields a simple `C₃₂`. -/
theorem metabelian_cayley_case2_girth17_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hgirth : GirthGe (CayleyGraph G S hS_symm hS_one) 17) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hB2 : b⁻¹ * b⁻¹ ≠ 1 := fun h => hb2 (by
    have := congrArg (fun x => b * b * x) h; simpa [mul_assoc] using this.symm)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hba1 : b * a ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_right h)
  have haB1 : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  let ws : List G :=
    [a, b, a, b, a, b⁻¹, a, b⁻¹,
     b⁻¹, a, b⁻¹, b⁻¹, a, b, b, b,
     b, a, b, a, b⁻¹, a, b⁻¹, a,
     b⁻¹, b⁻¹, b⁻¹, a, b, b, a, b]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    let c1 := gcomm a b
    let c2 := b * gcomm b a * b⁻¹
    let v := b⁻¹ * gcomm a (b⁻¹ * b⁻¹) * b
    have hc2_eq : c2 = gcomm (b * b * b⁻¹) (b * a * b⁻¹) := by
      simp only [c2, conj_gcomm]
    have hv_eq : v = gcomm (b⁻¹ * a * b) (b⁻¹ * (b⁻¹ * b⁻¹) * b) := by
      simp only [v, conj_gcomm]; group
    have h1v : c1 * v = v * c1 := by
      rw [hv_eq]; exact hM a b (b⁻¹ * a * b) (b⁻¹ * (b⁻¹ * b⁻¹) * b)
    have h2v : c2 * v = v * c2 := by
      rw [hc2_eq, hv_eq]
      exact hM (b * b * b⁻¹) (b * a * b⁻¹) (b⁻¹ * a * b) (b⁻¹ * (b⁻¹ * b⁻¹) * b)
    have huv : (c1 * c2) * v * (c1 * c2)⁻¹ * v⁻¹ = 1 := by
      calc (c1 * c2) * v * (c1 * c2)⁻¹ * v⁻¹
          = c1 * (c2 * v) * (c1 * c2)⁻¹ * v⁻¹ := by group
        _ = c1 * (v * c2) * (c1 * c2)⁻¹ * v⁻¹ := by rw [h2v]
        _ = (c1 * v) * c2 * (c1 * c2)⁻¹ * v⁻¹ := by group
        _ = (v * c1) * c2 * (c1 * c2)⁻¹ * v⁻¹ := by rw [h1v]
        _ = 1 := by group
    have hu_val : c1 * c2 = a * b * a * b * a * b⁻¹ * a * b⁻¹ := by
      simp only [c1, c2, gcomm, ha_inv]; group
    have hv_val : v = b⁻¹ * a * b⁻¹ * b⁻¹ * a * b * b * b := by
      simp only [v, gcomm, ha_inv]; group
    have hu_inv : (c1 * c2)⁻¹ = b * a * b * a * b⁻¹ * a * b⁻¹ * a := by
      rw [hu_val]; simp only [mul_inv_rev, ha_inv, inv_inv, mul_assoc]
    have hv_inv : v⁻¹ = b⁻¹ * b⁻¹ * b⁻¹ * a * b * b * a * b := by
      rw [hv_val]; simp only [mul_inv_rev, ha_inv, inv_inv, mul_assoc]
    have hws_eq : ws.prod = (c1 * c2) * v * (c1 * c2)⁻¹ * v⁻¹ := by
      rw [hu_val, hv_val, hu_inv, hv_inv]
      simp only [ws, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rw [hws_eq, huv]
  have hred : ∀ (i : ℕ) (hi : i < ws.length),
      ws[i] * ws[(i + 1) % ws.length]'(Nat.mod_lt _ (by omega)) ≠ 1 := by
    intro i hi
    simp only [ws, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i <;>
      first | exact hab1 | exact hba1 | exact hb2 | exact hBa1 | exact hB2 | exact haB1
  obtain ⟨c, hc, hcl⟩ := simple_cycle_of_word_of_girth hS_symm hS_one ws hws (by decide) hprod hred
    (by simpa [ws] using hgirth)
  exact ⟨5, 1, c, by omega, hc, by simpa [ws] using hcl⟩

/-! ### Pillar 1, Case 3 (Unconditional All-Order Two Non-Involution Pairs) -/

/-- Helper for Case 3: under `¬ HasPower`, `a` and `b` CANNOT commute (`a*b*a⁻¹*b⁻¹ = 1` gives `C₄`). -/
lemma case3_not_comm {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hcomm : a * b = b * a) : False := by
  have hA : a⁻¹ ∈ S := hS_symm a ha
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hbA1 : b * a⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h).symm
  exact false_of_c4_word hS_symm hS_one hno ha hb hA hB
    (by calc a * b * a⁻¹ * b⁻¹ = b * a * a⁻¹ * b⁻¹ := by rw [hcomm]
          _ = 1 := by group)
    hab1 hbA1

/-- Helper for Case 3: length-8 word contradiction when every length-1..4 cyclic subword is killed. -/
lemma case3_c8_false {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    (ws : List G) (hws : ∀ s ∈ ws, s ∈ S) (hlen : ws.length = 8) (hprod : ws.prod = 1)
    (hred : ∀ (i : ℕ), i < 8 → (cyclicSub ws i 2).prod ≠ 1)
    (hno3 : ∀ (i : ℕ), i < 8 → (cyclicSub ws i 3).prod ≠ 1) : False := by
  obtain ⟨d, i, hd1, hd4, hi, hsub⟩ :=
    exists_cyclicSub_of_not_hasPower hS_symm hS_one hno 3 (by omega) ws hws hlen hprod
  rw [hlen] at hd4 hi
  interval_cases d
  · have hmem : (cyclicSub ws i 1) = [ws[i]'(by omega)] := by
      simp only [cyclicSub]
      have h1 : ((ws ++ ws).drop i).take 1 = [(ws ++ ws)[i]'(by simp; omega)] := by
        rw [List.take_one_drop_eq_of_lt_length (by simp; omega)]
      rw [h1, List.getElem_append_left (by omega)]
    rw [hmem, List.prod_singleton] at hsub
    exact hS_one (hsub ▸ hws _ (List.getElem_mem _))
  · exact hred i hi hsub
  · exact hno3 i hi hsub
  · let s1 := ws[i % 8]'(by omega)
    let s2 := ws[(i + 1) % 8]'(by omega)
    let s3 := ws[(i + 2) % 8]'(by omega)
    let s4 := ws[(i + 3) % 8]'(by omega)
    have hcs4 : cyclicSub ws i 4 = [s1, s2, s3, s4] := by
      have hget : ∀ k, k < 4 → (ws ++ ws)[i + k]'(by simp; omega) = ws[(i + k) % 8]'(by omega) := by
        intro k hk
        by_cases hlt : i + k < 8
        · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
        · rw [List.getElem_append_right (by omega)]
          have hmod : (i + k) % 8 = i + k - 8 := by omega
          simp [hlen, hmod]
      simp only [cyclicSub]
      apply List.ext_getElem
      · simp [hlen]; omega
      · intro k hk1 hk2
        simp only [List.getElem_take, List.getElem_drop]
        have hk4 : k < 4 := by simpa using hk2
        rw [hget k hk4]
        interval_cases k <;> rfl
    have h12 : s1 * s2 ≠ 1 := by
      have hcs2 : cyclicSub ws (i % 8) 2 = [s1, s2] := by
        have hget : ∀ k, k < 2 → (ws ++ ws)[i % 8 + k]'(by simp; omega) = ws[(i % 8 + k) % 8]'(by omega) := by
          intro k hk
          by_cases hlt : i % 8 + k < 8
          · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
          · rw [List.getElem_append_right (by omega)]
            have hmod : (i % 8 + k) % 8 = i % 8 + k - 8 := by omega
            simp [hlen, hmod]
        simp only [cyclicSub]
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro k hk1 hk2
          simp only [List.getElem_take, List.getElem_drop]
          have hk2' : k < 2 := by simpa using hk2
          rw [hget k hk2']
          interval_cases k
          · simp [s1]
          · simp [s2, Nat.add_mod]
      have h := hred (i % 8) (by omega)
      rw [hcs2, List.prod_cons, List.prod_singleton] at h
      exact h
    have h23 : s2 * s3 ≠ 1 := by
      have hcs2 : cyclicSub ws ((i + 1) % 8) 2 = [s2, s3] := by
        have hget : ∀ k, k < 2 → (ws ++ ws)[(i + 1) % 8 + k]'(by simp; omega) =
            ws[((i + 1) % 8 + k) % 8]'(by omega) := by
          intro k hk
          by_cases hlt : (i + 1) % 8 + k < 8
          · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
          · rw [List.getElem_append_right (by omega)]
            have hmod : ((i + 1) % 8 + k) % 8 = (i + 1) % 8 + k - 8 := by omega
            simp [hlen, hmod]
        simp only [cyclicSub]
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro k hk1 hk2
          simp only [List.getElem_take, List.getElem_drop]
          have hk2' : k < 2 := by simpa using hk2
          rw [hget k hk2']
          interval_cases k
          · simp [s2]
          · simp [s3, Nat.add_mod, Nat.add_assoc]
      have h := hred ((i + 1) % 8) (by omega)
      rw [hcs2, List.prod_cons, List.prod_singleton] at h
      exact h
    rw [hcs4] at hsub
    simp only [List.prod_cons, List.prod_nil, mul_one] at hsub
    exact false_of_c4_word hS_symm hS_one hno
      (hws _ (List.getElem_mem _)) (hws _ (List.getElem_mem _))
      (hws _ (List.getElem_mem _)) (hws _ (List.getElem_mem _))
      (by simpa [mul_assoc] using hsub) h12 h23

/-- Case 3 Orbit 5a: `a⁻¹ * a⁻¹ * b⁻¹ * a * b = 1` (`b⁻¹ * a * b = a²`) yields `False` under `¬ HasPower`. -/
lemma case3_orb_5a {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (_hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hrel : a⁻¹ * a⁻¹ * b⁻¹ * a * b = 1) : False := by
  have hA : a⁻¹ ∈ S := hS_symm a ha
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hnc : a * b ≠ b * a := fun h => case3_not_comm hS_symm hS_one hno ha hb hab hab' h
  have hconj : b⁻¹ * a * b = a * a := by
    have := congrArg (fun x => a * a * x) hrel
    simpa [mul_assoc] using this
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hA2 : a⁻¹ * a⁻¹ ≠ 1 := fun h => ha2 (by
    have := congrArg (fun x => a * a * x) h; simpa [mul_assoc] using this.symm)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  have hbA1 : b * a⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h).symm
  have hAB1 : a⁻¹ * b⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_right this)
  let ws : List G := [b⁻¹, a, a, b, a⁻¹, a⁻¹, a⁻¹, a⁻¹]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    have h4 : b⁻¹ * (a * a) * b = a * a * a * a := by
      calc b⁻¹ * (a * a) * b = (b⁻¹ * a * b) * (b⁻¹ * a * b) := by group
        _ = (a * a) * (a * a) := by rw [hconj]
        _ = a * a * a * a := by group
    simp only [ws, List.prod_cons, List.prod_nil, mul_one]
    have := congrArg (fun x => x * a⁻¹ * a⁻¹ * a⁻¹ * a⁻¹) h4
    simpa [mul_assoc] using this
  apply case3_c8_false hS_symm hS_one hno ws hws rfl hprod
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] <;>
      first | exact hBa1 | exact ha2 | exact hab1 | exact hbA1 | exact hA2 | exact hAB1
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one]
    · intro h; exact hnc (by
        have hb_eq : b = a * a := by
          have := congrArg (fun x => b * x) h; simpa [mul_assoc] using this.symm
        rw [hb_eq]; group)
    · intro h; exact hnc (by
        have hb_eq : b = a⁻¹ * a⁻¹ := by
          have := congrArg (fun x => a⁻¹ * a⁻¹ * x) h; simpa [mul_assoc] using this
        rw [hb_eq]; group)
    · intro h; exact hb1 (by
        have := congrArg (fun x => a⁻¹ * x * a) h; simpa [mul_assoc] using this)
    · intro h; exact hnc (by
        have hb_eq : b = a * a := by
          have := congrArg (fun x => x * a * a) h; simpa [mul_assoc] using this
        rw [hb_eq]; group)
    · intro h
      have ha3 : a * a * a = 1 := by
        have := congrArg (fun x => a * a * a * x) h; simpa [mul_assoc] using this.symm
      have ha2_eq : a * a = a⁻¹ := by
        have := congrArg (fun x => x * a⁻¹) ha3; simpa [mul_assoc] using this
      have hc4 : b⁻¹ * a * b * a = 1 := by rw [hconj, ha2_eq]; group
      exact false_of_c4_word hS_symm hS_one hno hB ha hb ha hc4 hBa1 hab1
    · intro h
      have ha3 : a * a * a = 1 := by
        have := congrArg (fun x => a * a * a * x) h; simpa [mul_assoc] using this.symm
      have ha2_eq : a * a = a⁻¹ := by
        have := congrArg (fun x => x * a⁻¹) ha3; simpa [mul_assoc] using this
      have hc4 : b⁻¹ * a * b * a = 1 := by rw [hconj, ha2_eq]; group
      exact false_of_c4_word hS_symm hS_one hno hB ha hb ha hc4 hBa1 hab1
    · intro h; exact hnc (by
        have hb_eq : b = a⁻¹ * a⁻¹ := by
          have := congrArg (fun x => x * b) h; simpa [mul_assoc] using this.symm
        rw [hb_eq]; group)
    · intro h; exact hb1 (by
        have := congrArg (fun x => b * (a * x * a⁻¹)) h; simpa [mul_assoc] using this.symm)

/-- Case 3 Orbit 5b: `a⁻¹ * a⁻¹ * b⁻¹ * a * b⁻¹ = 1` yields `False` under `IsMetabelian G` and `¬ HasPower`. -/
lemma case3_orb_5b {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (_hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hrel : a⁻¹ * a⁻¹ * b⁻¹ * a * b⁻¹ = 1) : False := by
  have hA : a⁻¹ ∈ S := hS_symm a ha
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hnc : a * b ≠ b * a := fun h => case3_not_comm hS_symm hS_one hno ha hb hab hab' h
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hA2 : a⁻¹ * a⁻¹ ≠ 1 := fun h => ha2 (by
    have := congrArg (fun x => a * a * x) h; simpa [mul_assoc] using this.symm)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have haB1 : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  have hbA1 : b * a⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h).symm
  have hAB1 : a⁻¹ * b⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_right this)
  have hsq : b⁻¹ * a * b⁻¹ = a * a := by
    have := congrArg (fun x => a * a * x) hrel
    simpa [mul_assoc] using this
  have hg0 : a * b * b = gcomm a⁻¹ b⁻¹ := by
    simp only [gcomm, inv_inv]
    have h1 := congrArg (fun x => a * x * b * b) hrel
    simpa [mul_assoc] using h1.symm
  let g0 := a * b * b
  let g1 := b * g0 * b⁻¹
  let g2 := b * g1 * b⁻¹
  let g3 := b * g2 * b⁻¹
  have hg2_g0 : g2 * g0 = g1 := by
    have h1 : g2 * g0 = b * b * (a * a) * b * b := by simp only [g2, g1, g0]; group
    rw [h1, ← hsq]
    simp only [g1, g0]; group
  have hg3_g1 : g3 * g1 = g2 := by
    have := congrArg (fun x => b * x * b⁻¹) hg2_g0
    simpa only [g3, g2, g1, mul_assoc] using this
  have hcomm_32 : g3 * g2 = g2 * g3 := by
    have h2 : g2 = gcomm (b * b * a⁻¹ * b⁻¹ * b⁻¹) (b * b * b⁻¹ * b⁻¹ * b⁻¹) := by
      simp only [g2, g1, g0, hg0, conj_gcomm]; group
    have h3 : g3 = gcomm (b * b * b * a⁻¹ * b⁻¹ * b⁻¹ * b⁻¹) (b * b * b * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹) := by
      simp only [g3, g2, g1, g0, hg0, conj_gcomm]; group
    rw [h2, h3]; exact (hM _ _ _ _).symm
  have hg3_g0 : g3 * g0 = 1 := by
    have h1 : g3 * (g2 * g0) = g2 := by rw [hg2_g0]; exact hg3_g1
    have h2 : g2 * (g3 * g0) = g2 * 1 := by
      calc g2 * (g3 * g0) = (g2 * g3) * g0 := by group
        _ = (g3 * g2) * g0 := by rw [hcomm_32]
        _ = g3 * (g2 * g0) := by group
        _ = g2 := h1
        _ = g2 * 1 := by group
    exact mul_left_cancel h2
  have ha3_eq : b * b * b * (a * a * a) * (b * b * b) = 1 := by
    have h1 : a * a * a = a * b⁻¹ * a * b⁻¹ := by
      calc a * a * a = a * (a * a) := by group
        _ = a * (b⁻¹ * a * b⁻¹) := by rw [← hsq]
        _ = a * b⁻¹ * a * b⁻¹ := by group
    rw [h1]
    have h2 : g3 * g0 = b * b * b * a * b⁻¹ * a * b * b := by
      simp only [g3, g2, g1, g0]; group
    have h3 : b * b * b * (a * b⁻¹ * a * b⁻¹) * (b * b * b) = g3 * g0 := by
      rw [h2]; group
    rw [h3, hg3_g0]
  have ha3_comm : a * a * a * b = b * (a * a * a) := by
    have ha3_val : a * a * a = b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ := by
      have := congrArg (fun x => b⁻¹ * b⁻¹ * b⁻¹ * x * b⁻¹ * b⁻¹ * b⁻¹) ha3_eq
      simpa [mul_assoc] using this
    rw [ha3_val]; group
  let ws : List G := [a, a, a, b, a⁻¹, a⁻¹, a⁻¹, b⁻¹]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    simp only [ws, List.prod_cons, List.prod_nil, mul_one]
    calc a * (a * (a * (b * (a⁻¹ * (a⁻¹ * (a⁻¹ * b⁻¹))))))
        = (a * a * a * b) * a⁻¹ * a⁻¹ * a⁻¹ * b⁻¹ := by group
      _ = (b * (a * a * a)) * a⁻¹ * a⁻¹ * a⁻¹ * b⁻¹ := by rw [ha3_comm]
      _ = 1 := by group
  apply case3_c8_false hS_symm hS_one hno ws hws rfl hprod
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] <;>
      first | exact ha2 | exact hab1 | exact hbA1 | exact hA2 | exact hAB1 | exact hBa1
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one]
    · intro h
      have ha2_eq : a * a = a⁻¹ := by
        have := congrArg (fun x => x * a⁻¹) h; simpa [mul_assoc] using this
      have hc4 : a * b⁻¹ * a * b⁻¹ = 1 := by
        calc a * b⁻¹ * a * b⁻¹ = a * (b⁻¹ * a * b⁻¹) := by group
          _ = a * (a * a) := by rw [hsq]
          _ = a * a⁻¹ := by rw [ha2_eq]
          _ = 1 := by group
      exact false_of_c4_word hS_symm hS_one hno ha hB ha hB hc4 haB1 hBa1
    · intro h; exact hnc (by
        have hb_eq : b = a⁻¹ * a⁻¹ := by
          have := congrArg (fun x => a⁻¹ * a⁻¹ * x) h; simpa [mul_assoc] using this
        rw [hb_eq]; group)
    · intro h; exact hb1 (by
        have := congrArg (fun x => a⁻¹ * x * a) h; simpa [mul_assoc] using this)
    · intro h; exact hnc (by
        have hb_eq : b = a * a := by
          have := congrArg (fun x => x * a * a) h; simpa [mul_assoc] using this
        rw [hb_eq]; group)
    · intro h
      have ha3 : a * a * a = 1 := by
        have := congrArg (fun x => a * a * a * x) h; simpa [mul_assoc] using this.symm
      have ha2_eq : a * a = a⁻¹ := by
        have := congrArg (fun x => x * a⁻¹) ha3; simpa [mul_assoc] using this
      have hc4 : a * b⁻¹ * a * b⁻¹ = 1 := by
        calc a * b⁻¹ * a * b⁻¹ = a * (b⁻¹ * a * b⁻¹) := by group
          _ = a * (a * a) := by rw [hsq]
          _ = a * a⁻¹ := by rw [ha2_eq]
          _ = 1 := by group
      exact false_of_c4_word hS_symm hS_one hno ha hB ha hB hc4 haB1 hBa1
    · intro h; exact hnc (by
        have hb_eq : b = a⁻¹ * a⁻¹ := by
          have := congrArg (fun x => x * b) h; simpa [mul_assoc] using this.symm
        rw [hb_eq]; group)
    · intro h; exact hb1 (by
        have := congrArg (fun x => b * (a * x * a⁻¹)) h; simpa [mul_assoc] using this.symm)
    · intro h; exact hnc (by
        have hb_eq : b = a * a := by
          have := congrArg (fun x => b * x) h; simpa [mul_assoc] using this.symm
        rw [hb_eq]; group)

/-- Case 3 Orbit 6a: `a⁻¹ * a⁻¹ * b * a * a * b = 1` (`a⁻² * b * a² = b⁻¹`) yields `False`. -/
lemma case3_orb_6a {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hrel : a⁻¹ * a⁻¹ * b * a * a * b = 1) : False := by
  have hA : a⁻¹ ∈ S := hS_symm a ha
  have hnc : a * b ≠ b * a := fun h => case3_not_comm hS_symm hS_one hno ha hb hab hab' h
  have hA2 : a⁻¹ * a⁻¹ ≠ 1 := fun h => ha2 (by
    have := congrArg (fun x => a * a * x) h; simpa [mul_assoc] using this.symm)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hba1 : b * a ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_right h)
  have hAb1 : a⁻¹ * b ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h)
  have hbA1 : b * a⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h).symm
  let ws : List G := [a⁻¹, a⁻¹, b, b, a, a, b, b]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    have hconj : a⁻¹ * a⁻¹ * b * a * a = b⁻¹ := by
      have := congrArg (fun x => x * b⁻¹) hrel; simpa [mul_assoc] using this
    simp only [ws, List.prod_cons, List.prod_nil, mul_one]
    calc a⁻¹ * (a⁻¹ * (b * (b * (a * (a * (b * b))))))
        = (a⁻¹ * a⁻¹ * b * a * a) * (a⁻¹ * a⁻¹ * b * a * a) * b * b := by group
      _ = b⁻¹ * b⁻¹ * b * b := by rw [hconj]
      _ = 1 := by group
  apply case3_c8_false hS_symm hS_one hno ws hws rfl hprod
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] <;>
      first | exact hA2 | exact hAb1 | exact hb2 | exact hba1 | exact ha2 | exact hab1 | exact hbA1
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one]
    all_goals
      intro h; exact hnc (by
        first
        | (have hb_eq : b = a * a := by
            have := congrArg (fun x => a * a * x) h; simpa [mul_assoc] using this
          rw [hb_eq]; group)
        | (have ha_eq : a = b * b := by
            have := congrArg (fun x => a * x) h; simpa [mul_assoc] using this.symm
          rw [ha_eq]; group)
        | (have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun x => b⁻¹ * b⁻¹ * x) h; simpa [mul_assoc] using this
          rw [ha_eq]; group)
        | (have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun x => x * a⁻¹ * a⁻¹) h; simpa [mul_assoc] using this
          rw [hb_eq]; group)
        | (have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun x => a⁻¹ * a⁻¹ * x) h; simpa [mul_assoc] using this
          rw [hb_eq]; group)
        | (have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun x => x * b⁻¹ * b⁻¹) h; simpa [mul_assoc] using this
          rw [ha_eq]; group)
        | (have ha_eq : a = b * b := by
            have := congrArg (fun x => x * a) h; simpa [mul_assoc] using this.symm
          rw [ha_eq]; group)
        | (have hb_eq : b = a * a := by
            have := congrArg (fun x => x * a * a) h; simpa [mul_assoc] using this
          rw [hb_eq]; group))

/-- Case 3 Orbit 6b: `a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * a * b = 1` (`b * a = gcomm a⁻¹ b⁻¹`) yields `False`. -/
lemma case3_orb_6b {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hrel : a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * a * b = 1) : False := by
  have hA : a⁻¹ ∈ S := hS_symm a ha
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hnc : a * b ≠ b * a := fun h => case3_not_comm hS_symm hS_one hno ha hb hab hab' h
  have ha1 : a ≠ 1 := fun h => hS_one (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hA2 : a⁻¹ * a⁻¹ ≠ 1 := fun h => ha2 (by
    have := congrArg (fun x => a * a * x) h; simpa [mul_assoc] using this.symm)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hba1 : b * a ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_right h)
  have haB1 : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  have hAB1 : a⁻¹ * b⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_right this)
  have hBA1 : b⁻¹ * a⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_left this)
  have hba_eq : b * a = gcomm a⁻¹ b⁻¹ := by
    simp only [gcomm, inv_inv]
    have := congrArg (fun x => b * a * x) hrel
    simpa [mul_assoc] using this.symm
  have hab_eq : a * b = a * gcomm a⁻¹ b⁻¹ * a⁻¹ := by
    rw [← hba_eq]; group
  have hcomm_ab_ba : (a * b) * (b * a) = (b * a) * (a * b) := by
    rw [hab_eq, conj_gcomm, hba_eq]
    exact hM _ _ _ _
  let ws : List G := [a, b, b, a, b⁻¹, a⁻¹, a⁻¹, b⁻¹]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    simp only [ws, List.prod_cons, List.prod_nil, mul_one]
    calc a * (b * (b * (a * (b⁻¹ * (a⁻¹ * (a⁻¹ * b⁻¹))))))
        = ((a * b) * (b * a)) * b⁻¹ * a⁻¹ * a⁻¹ * b⁻¹ := by group
      _ = ((b * a) * (a * b)) * b⁻¹ * a⁻¹ * a⁻¹ * b⁻¹ := by rw [hcomm_ab_ba]
      _ = 1 := by group
  apply case3_c8_false hS_symm hS_one hno ws hws rfl hprod
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] <;>
      first | exact hab1 | exact hb2 | exact hba1 | exact haB1 | exact hBA1 | exact hA2 | exact hAB1 | exact hBa1
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one]
    all_goals
      intro h
      first
      | exact hnc (by
          have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun x => x * b⁻¹ * b⁻¹) h; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hnc (by
          have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun x => b⁻¹ * b⁻¹ * x) h; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact ha1 (by
          have := congrArg (fun x => b⁻¹ * x * b) h; simpa [mul_assoc] using this)
      | exact hb1 (by
          have := congrArg (fun x => b * (a⁻¹ * x * a)) h; simpa [mul_assoc] using this.symm)
      | exact hnc (by
          have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun x => b * x) h; simpa [mul_assoc] using this.symm
          rw [hb_eq]; group)
      | exact hnc (by
          have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun x => x * b) h; simpa [mul_assoc] using this.symm
          rw [hb_eq]; group)
      | exact hb1 (by
          have := congrArg (fun x => b * (a * x * a⁻¹)) h; simpa [mul_assoc] using this.symm)
      | exact ha1 (by
          have := congrArg (fun x => b * x * b⁻¹) h; simpa [mul_assoc] using this)

/-- Case 3 Orbit 7ab: if `b` commutes with `a * b * a⁻¹`, yields `False` under `¬ HasPower`. -/
lemma case3_orb_7ab {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (_ha2 : a * a ≠ 1) (_hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hcomm : b * (a * b * a⁻¹) = (a * b * a⁻¹) * b) : False := by
  have hA : a⁻¹ ∈ S := hS_symm a ha
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hnc : a * b ≠ b * a := fun h => case3_not_comm hS_symm hS_one hno ha hb hab hab' h
  have ha1 : a ≠ 1 := fun h => hS_one (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hba1 : b * a ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_right h)
  have haB1 : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  have hAb1 : a⁻¹ * b ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h)
  have hbA1 : b * a⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h).symm
  have hAB1 : a⁻¹ * b⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_right this)
  have hBA1 : b⁻¹ * a⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_left this)
  let ws : List G := [b, a, b, a⁻¹, b⁻¹, a, b⁻¹, a⁻¹]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    simp only [ws, List.prod_cons, List.prod_nil, mul_one]
    calc b * (a * (b * (a⁻¹ * (b⁻¹ * (a * (b⁻¹ * a⁻¹))))))
        = (b * (a * b * a⁻¹)) * b⁻¹ * a * b⁻¹ * a⁻¹ := by group
      _ = ((a * b * a⁻¹) * b) * b⁻¹ * a * b⁻¹ * a⁻¹ := by rw [hcomm]
      _ = 1 := by group
  apply case3_c8_false hS_symm hS_one hno ws hws rfl hprod
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] <;>
      first | exact hba1 | exact hab1 | exact hbA1 | exact hAB1 | exact hBa1 | exact haB1 | exact hBA1 | exact hAb1
  · intro i hi
    interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one]
    all_goals
      intro h
      first
      | exact hnc (by
          have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun x => b⁻¹ * x * b⁻¹) h; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hb1 (by
          have := congrArg (fun x => a⁻¹ * x * a) h; simpa [mul_assoc] using this)
      | exact ha1 (by
          have := congrArg (fun x => a * (b⁻¹ * x * b)) h; simpa [mul_assoc] using this.symm)
      | exact hb1 (by
          have := congrArg (fun x => b * (a * x * a⁻¹)) h; simpa [mul_assoc] using this.symm)
      | exact hnc (by
          have ha_eq : a = b * b := by
            have := congrArg (fun x => b * x * b) h; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hb1 (by
          have := congrArg (fun x => b * (a⁻¹ * x * a)) h; simpa [mul_assoc] using this.symm)
      | exact ha1 (by
          have := congrArg (fun x => a * (b * x * b⁻¹)) h; simpa [mul_assoc] using this.symm)
      | exact hb1 (by
          have := congrArg (fun x => a * x * a⁻¹) h; simpa [mul_assoc] using this)

/-- Case 3 Orbit 7a: `a⁻¹ * a⁻¹ * b⁻¹ * a * b⁻¹ * a * b = 1` implies `b` is a commutator, hence `False`. -/
lemma case3_orb_7a {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hrel : a⁻¹ * a⁻¹ * b⁻¹ * a * b⁻¹ * a * b = 1) : False := by
  have hb_comm : b = (a * a) * gcomm a⁻¹ b⁻¹ * (a * a)⁻¹ := by
    simp only [gcomm, inv_inv]
    have h4 : a⁻¹ * b⁻¹ * a * b = a⁻¹ * a⁻¹ * b * a * a := by
      have h5 := congrArg (fun x => b * a * a * x) hrel
      have h6 : a * b⁻¹ * a * b = b * a * a := by simpa [mul_assoc] using h5
      have h9 := congrArg (fun x => a⁻¹ * x) h6
      simpa [mul_assoc] using h9
    have h10 := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) h4.symm
    simpa [mul_assoc] using h10
  apply case3_orb_7ab hS_symm hS_one hno ha hb ha2 hb2 hab hab'
  rw [hb_comm, conj_gcomm, conj_gcomm]
  exact hM _ _ _ _

/-- Case 3 Orbit 7b: `a⁻¹ * a⁻¹ * b⁻¹ * a * b * a * b⁻¹ = 1` implies `b` is a commutator, hence `False`. -/
lemma case3_orb_7b {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹)
    (hrel : a⁻¹ * a⁻¹ * b⁻¹ * a * b * a * b⁻¹ = 1) : False := by
  have hb_comm : b = a⁻¹ * gcomm a⁻¹ b⁻¹ * a := by
    simp only [gcomm, inv_inv]
    have h1 := congrArg (fun x => x * b) hrel
    simpa [mul_assoc] using h1.symm
  apply case3_orb_7ab hS_symm hS_one hno ha hb ha2 hb2 hab hab'
  rw [hb_comm, conj_gcomm, conj_gcomm]
  exact hM _ _ _ _

/-- Theorem 2 (Unconditional All-Order Case 3 Closure):
For ANY metabelian group `G` (finite or infinite) and ANY symmetric `S ⊆ G \ {1}` containing
two distinct non-involution inverse pairs `{a, a⁻¹, b, b⁻¹}`, `CayleyGraph G S` unconditionally
satisfies `HasPower` (contains a simple `C₄`, `C₈`, or `C₁₆`). -/
theorem metabelian_cayley_two_noninvol_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab' : a ≠ b⁻¹) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  by_contra hno
  have hA : a⁻¹ ∈ S := hS_symm a ha
  have hB : b⁻¹ ∈ S := hS_symm b hb
  have hA2 : a⁻¹ * a⁻¹ ≠ 1 := fun h => ha2 (by
    have := congrArg (fun x => a * a * x) h; simpa [mul_assoc] using this.symm)
  have hB2 : b⁻¹ * b⁻¹ ≠ 1 := fun h => hb2 (by
    have := congrArg (fun x => b * b * x) h; simpa [mul_assoc] using this.symm)
  have hnc : a * b ≠ b * a := fun h => case3_not_comm hS_symm hS_one hno ha hb hab hab' h
  have ha1 : a ≠ 1 := fun h => hS_one (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hA1 : a⁻¹ ≠ 1 := fun h => hS_one (h ▸ hA)
  have hB1 : b⁻¹ ≠ 1 := fun h => hS_one (h ▸ hB)
  have hab1 : a * b ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_left h)
  have hba1 : b * a ≠ 1 := fun h => hab' (eq_inv_of_mul_eq_one_right h)
  have haB1 : a * b⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h)
  have hBa1 : b⁻¹ * a ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h).symm
  have hAb1 : a⁻¹ * b ≠ 1 := fun h => hab (eq_of_inv_mul_eq_one h)
  have hbA1 : b * a⁻¹ ≠ 1 := fun h => hab (eq_of_mul_inv_eq_one h).symm
  have hAB1 : a⁻¹ * b⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_right this)
  have hBA1 : b⁻¹ * a⁻¹ ≠ 1 := fun h => hab' (by
    have := congrArg Inv.inv h; simpa [mul_inv_rev] using eq_inv_of_mul_eq_one_left this)
  have hba : b ≠ a := hab.symm
  have hba' : b ≠ a⁻¹ := fun h => hab' (by rw [h, inv_inv])
  have hAb : a⁻¹ ≠ b := fun h => hab' (by rw [← h, inv_inv])
  have hAb' : a⁻¹ ≠ b⁻¹ := fun h => hab (inv_injective h)
  have haB : a ≠ b⁻¹ := hab'
  have haB' : a ≠ (b⁻¹)⁻¹ := by simpa using hab
  have hAB : a⁻¹ ≠ b⁻¹ := hAb'
  have hAB' : a⁻¹ ≠ (b⁻¹)⁻¹ := by simpa using hAb
  have hbA : b ≠ a⁻¹ := hba'
  have hbA' : b ≠ (a⁻¹)⁻¹ := by simpa using hba
  have hBa : b⁻¹ ≠ a := hab'.symm
  have hBa' : b⁻¹ ≠ a⁻¹ := hAb'.symm
  have hBA : b⁻¹ ≠ a⁻¹ := hBa'
  have hBA' : b⁻¹ ≠ (a⁻¹)⁻¹ := by simpa using hBa
  let ws : List G := [a, b, a⁻¹, b⁻¹, a⁻¹, b⁻¹, a, b, b, a, b⁻¹, a⁻¹, b⁻¹, a⁻¹, b, a]
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    have hcomm := hM a b a⁻¹ b⁻¹
    have h1 : gcomm a b * gcomm a⁻¹ b⁻¹ * (gcomm a b)⁻¹ * (gcomm a⁻¹ b⁻¹)⁻¹ = 1 := by
      rw [hcomm]; group
    simp only [gcomm, inv_inv, mul_inv_rev] at h1
    simpa only [ws, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using h1
  have hno_len3_ab : ∀ x y z : G,
      (x = a ∨ x = a⁻¹ ∨ x = b ∨ x = b⁻¹) →
      (y = a ∨ y = a⁻¹ ∨ y = b ∨ y = b⁻¹) →
      (z = a ∨ z = a⁻¹ ∨ z = b ∨ z = b⁻¹) →
      x * y ≠ 1 → y * z ≠ 1 → z * x ≠ 1 →
      x * y * z = 1 → (x = y ∧ y = z) := by
    intro x y z hx hy hz hxy hyz hzx hxyz
    by_contra hne
    rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    try (exfalso; exact hne ⟨rfl, rfl⟩)
    all_goals
      first
      | exact hxy (by group)
      | exact hyz (by group)
      | exact hzx (by group)
      | exact ha1 (by have := congrArg (fun t => b⁻¹ * t * b) hxyz; simpa [mul_assoc] using this)
      | exact ha1 (by have := congrArg (fun t => b * t * b⁻¹) hxyz; simpa [mul_assoc] using this)
      | exact hb1 (by have := congrArg (fun t => a⁻¹ * t * a) hxyz; simpa [mul_assoc] using this)
      | exact hb1 (by have := congrArg (fun t => a * t * a⁻¹) hxyz; simpa [mul_assoc] using this)
      | exact hA1 (by have := congrArg (fun t => b⁻¹ * t * b) hxyz; simpa [mul_assoc] using this)
      | exact hA1 (by have := congrArg (fun t => b * t * b⁻¹) hxyz; simpa [mul_assoc] using this)
      | exact hB1 (by have := congrArg (fun t => a⁻¹ * t * a) hxyz; simpa [mul_assoc] using this)
      | exact hB1 (by have := congrArg (fun t => a * t * a⁻¹) hxyz; simpa [mul_assoc] using this)
      | exact hnc (by
          have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun t => a⁻¹ * a⁻¹ * t) hxyz; simpa [mul_assoc] using this
          rw [hb_eq]; group)
      | exact hnc (by
          have hb_eq : b = a * a := by
            have := congrArg (fun t => t * b) hxyz; simpa [mul_assoc] using this.symm
          rw [hb_eq]; group)
      | exact hnc (by
          have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun t => a⁻¹ * t * a⁻¹) hxyz; simpa [mul_assoc] using this
          rw [hb_eq]; group)
      | exact hnc (by
          have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun t => t * b⁻¹ * b⁻¹) hxyz; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hnc (by
          have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun t => b⁻¹ * t * b⁻¹) hxyz; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hnc (by
          have ha_eq : a = b * b := by
            have := congrArg (fun t => t * a) hxyz; simpa [mul_assoc] using this.symm
          rw [ha_eq]; group)
      | exact hnc (by
          have hb_eq : b = a * a := by
            have := congrArg (fun t => a * t * a) hxyz; simpa [mul_assoc] using this
          rw [hb_eq]; group)
      | exact hnc (by
          have ha_eq : a = b * b := by
            have := congrArg (fun t => b * t * b) hxyz; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hnc (by
          have hb_eq : b = a * a := by
            have := congrArg (fun t => a * a * t) hxyz; simpa [mul_assoc] using this
          rw [hb_eq]; group)
      | exact hnc (by
          have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun t => t * a⁻¹ * a⁻¹) hxyz; simpa [mul_assoc] using this
          rw [hb_eq]; group)
      | exact hnc (by
          have ha_eq : a = b * b := by
            have := congrArg (fun t => b * b * t) hxyz; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hnc (by
          have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun t => b⁻¹ * b⁻¹ * t) hxyz; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hnc (by
          have hb_eq : b = a * a := by
            have := congrArg (fun t => t * a * a) hxyz; simpa [mul_assoc] using this
          rw [hb_eq]; group)
      | exact hnc (by
          have ha_eq : a = b * b := by
            have := congrArg (fun t => t * b * b) hxyz; simpa [mul_assoc] using this
          rw [ha_eq]; group)
      | exact hnc (by
          have hb_eq : b = a⁻¹ * a⁻¹ := by
            have := congrArg (fun t => b * t) hxyz; simpa [mul_assoc] using this.symm
          rw [hb_eq]; group)
      | exact hnc (by
          have ha_eq : a = b⁻¹ * b⁻¹ := by
            have := congrArg (fun t => a * t) hxyz; simpa [mul_assoc] using this.symm
          rw [ha_eq]; group)
  have hno_c8_sub : ∀ (sub : List G), sub.length = 8 →
      (∀ s ∈ sub, s = a ∨ s = a⁻¹ ∨ s = b ∨ s = b⁻¹) →
      sub.prod = 1 →
      (∀ i < 8, (cyclicSub sub i 2).prod ≠ 1) →
      (∀ i < 8, ¬ (sub[i % 8]'(by omega) = sub[(i + 1) % 8]'(by omega) ∧
                   sub[(i + 1) % 8]'(by omega) = sub[(i + 2) % 8]'(by omega))) → False := by
    intro sub hsl hsubS hsubp hsub2 hno3eq
    apply case3_c8_false hS_symm hS_one hno sub
    · intro s hs; rcases hsubS s hs with rfl | rfl | rfl | rfl <;> assumption
    · exact hsl
    · exact hsubp
    · exact hsub2
    · intro i hi h3
      let x := sub[i % 8]'(by omega)
      let y := sub[(i + 1) % 8]'(by omega)
      let z := sub[(i + 2) % 8]'(by omega)
      have hcs3 : cyclicSub sub i 3 = [x, y, z] := by
        have hget : ∀ k, k < 3 → (sub ++ sub)[i + k]'(by simp [hsl]; omega) =
            sub[(i + k) % 8]'(by omega) := by
          intro k hk
          by_cases hlt : i + k < 8
          · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
          · rw [List.getElem_append_right (by omega)]
            have hmod : (i + k) % 8 = i + k - 8 := by omega
            simp [hsl, hmod]
        simp only [cyclicSub]
        apply List.ext_getElem
        · simp [hsl]; omega
        · intro k hk1 hk2
          simp only [List.getElem_take, List.getElem_drop]
          have hk3 : k < 3 := by simpa using hk2
          rw [hget k hk3]
          interval_cases k <;> rfl
      rw [hcs3, List.prod_cons, List.prod_cons, List.prod_singleton] at h3
      have hxy : x * y ≠ 1 := by
        have h := hsub2 i hi
        have hcs2 : cyclicSub sub i 2 = [x, y] := by
          have hget : ∀ k, k < 2 → (sub ++ sub)[i + k]'(by simp [hsl]; omega) =
              sub[(i + k) % 8]'(by omega) := by
            intro k hk
            by_cases hlt : i + k < 8
            · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
            · rw [List.getElem_append_right (by omega)]
              have hmod : (i + k) % 8 = i + k - 8 := by omega
              simp [hsl, hmod]
          simp only [cyclicSub]
          apply List.ext_getElem
          · simp [hsl]; omega
          · intro k hk1 hk2
            simp only [List.getElem_take, List.getElem_drop]
            have hk2' : k < 2 := by simpa using hk2
            rw [hget k hk2']
            interval_cases k <;> rfl
        rw [hcs2, List.prod_cons, List.prod_singleton] at h
        exact h
      have hyz : y * z ≠ 1 := by
        have h := hsub2 ((i + 1) % 8) (by omega)
        have hcs2 : cyclicSub sub ((i + 1) % 8) 2 = [y, z] := by
          have hget : ∀ k, k < 2 → (sub ++ sub)[(i + 1) % 8 + k]'(by simp [hsl]; omega) =
              sub[((i + 1) % 8 + k) % 8]'(by omega) := by
            intro k hk
            by_cases hlt : (i + 1) % 8 + k < 8
            · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
            · rw [List.getElem_append_right (by omega)]
              have hmod : ((i + 1) % 8 + k) % 8 = (i + 1) % 8 + k - 8 := by omega
              simp [hsl, hmod]
          simp only [cyclicSub]
          apply List.ext_getElem
          · simp [hsl]; omega
          · intro k hk1 hk2
            simp only [List.getElem_take, List.getElem_drop]
            have hk2' : k < 2 := by simpa using hk2
            rw [hget k hk2']
            interval_cases k
            · simp [y]
            · simp [z, Nat.add_mod, Nat.add_assoc]
        rw [hcs2, List.prod_cons, List.prod_singleton] at h
        exact h
      by_cases hzx : z * x = 1
      · have hy1 : y = 1 := by
          have := congrArg (fun t => z * t * z⁻¹) h3
          have h4 : (z * x) * y = 1 := by simpa [mul_assoc] using this
          simpa [hzx] using h4
        exact hS_one (hy1 ▸ (by rcases hsubS y (List.getElem_mem _) with rfl | rfl | rfl | rfl <;> assumption))
      · exact hno3eq i hi (hno_len3_ab x y z
          (hsubS _ (List.getElem_mem _)) (hsubS _ (List.getElem_mem _)) (hsubS _ (List.getElem_mem _))
          hxy hyz hzx (by simpa [mul_assoc] using h3))
  obtain ⟨d, i, hd1, hd8, hi, hsub⟩ :=
    exists_cyclicSub_of_not_hasPower hS_symm hS_one hno 4 (by omega) ws hws rfl hprod
  simp only [ws, List.length_cons, List.length_nil] at hd8 hi
  interval_cases d
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact ha1 hsub | exact hb1 hsub | exact hA1 hsub | exact hB1 hsub
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact hab1 hsub | exact hba1 hsub | exact haB1 hsub | exact hBa1 hsub |
        exact hAb1 hsub | exact hbA1 hsub | exact hAB1 hsub | exact hBA1 hsub |
        exact ha2 hsub | exact hb2 hsub | exact hA2 hsub | exact hB2 hsub
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    all_goals
      have h3 := hno_len3_ab _ _ _ (by simp) (by simp) (by simp)
        (by first | exact hab1 | exact hba1 | exact haB1 | exact hBa1 |
          exact hAb1 | exact hbA1 | exact hAB1 | exact hBA1 |
          exact ha2 | exact hb2 | exact hA2 | exact hB2)
        (by first | exact hab1 | exact hba1 | exact haB1 | exact hBa1 |
          exact hAb1 | exact hbA1 | exact hAB1 | exact hBA1 |
          exact ha2 | exact hb2 | exact hA2 | exact hB2)
        (by intro h; first | exact hab1 h | exact hba1 h | exact haB1 h | exact hBa1 h |
          exact hAb1 h | exact hbA1 h | exact hAB1 h | exact hBA1 h |
          exact ha2 h | exact hb2 h | exact hA2 h | exact hB2 h |
          (have : _ = (1 : G) := by
            have := congrArg (fun t => _ * t) hsub; simp [mul_assoc, h] at this; exact this
           first | exact ha1 this | exact hb1 this | exact hA1 this | exact hB1 this))
        (by simpa [mul_assoc] using hsub)
      first | exact hab h3.1 | exact hab h3.2 | exact hba h3.1 | exact hba h3.2 |
        exact haB h3.1 | exact haB h3.2 | exact hBa h3.1 | exact hBa h3.2 |
        exact hAb h3.1 | exact hAb h3.2 | exact hbA h3.1 | exact hbA h3.2 |
        exact hAB h3.1 | exact hAB h3.2 | exact hBA h3.1 | exact hBA h3.2
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      exact false_of_c4_word hS_symm hS_one hno
        (by assumption) (by assumption) (by assumption) (by assumption)
        (by simpa [mul_assoc] using hsub)
        (by first | exact hab1 | exact hba1 | exact haB1 | exact hBa1 |
          exact hAb1 | exact hbA1 | exact hAB1 | exact hBA1 |
          exact ha2 | exact hb2 | exact hA2 | exact hB2)
        (by first | exact hab1 | exact hba1 | exact haB1 | exact hBa1 |
          exact hAb1 | exact hbA1 | exact hAB1 | exact hBA1 |
          exact ha2 | exact hb2 | exact hA2 | exact hB2)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact hA1 (by have := congrArg (fun x => b⁻¹ * (a⁻¹ * x * a) * b) hsub; simpa [mul_assoc] using this)
    · have h3 : a⁻¹ * b⁻¹ * a⁻¹ = 1 := by
        have := congrArg (fun x => b⁻¹ * x * b) hsub; simpa [mul_assoc] using this
      exact hnc (by
        have hb_eq : b = a⁻¹ * a⁻¹ := by
          have := congrArg (fun x => a⁻¹ * x * a⁻¹) h3; simpa [mul_assoc] using this
        rw [hb_eq]; group)
    · have h3 : b⁻¹ * a⁻¹ * b⁻¹ = 1 := by
        have := congrArg (fun x => a * x * a⁻¹) hsub; simpa [mul_assoc] using this
      exact hnc (by
        have ha_eq : a = b⁻¹ * b⁻¹ := by
          have := congrArg (fun x => b⁻¹ * x * b⁻¹) h3; simpa [mul_assoc] using this
        rw [ha_eq]; group)
    · exact hB1 (by have := congrArg (fun x => a * (b * x * b⁻¹) * a⁻¹) hsub; simpa [mul_assoc] using this)
    · exact case3_orb_5a hS_symm hS_one hno hB hA hB2 hA2 hBA hBA' (by
        have := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) hsub
        simpa [mul_assoc] using this)
    · exact case3_orb_5b hS_symm hS_one hM hno hB hA hB2 hA2 hBA hBA' (by
        have := congrArg (fun x => a⁻¹ * b⁻¹ * x * b * a) hsub
        have h1 : b * b * a * b⁻¹ * a = 1 := by simpa [mul_assoc] using this
        have h2 := congrArg Inv.inv h1
        simpa [mul_inv_rev, mul_assoc] using h2)
    · exact case3_orb_5b hS_symm hS_one hM hno hB ha hB2 ha2 hBa hBa' (by
        have := congrArg (fun x => a⁻¹ * x * a) hsub
        simpa [mul_assoc] using this)
    · exact case3_orb_5a hS_symm hS_one hno hB ha hB2 ha2 hBa hBa' (by
        simpa [mul_assoc] using hsub)
    · exact hB1 (by have := congrArg (fun x => a⁻¹ * (b⁻¹ * x * b) * a) hsub; simpa [mul_assoc] using this)
    · have h3 : b⁻¹ * a⁻¹ * b⁻¹ = 1 := by
        have := congrArg (fun x => a⁻¹ * x * a) hsub; simpa [mul_assoc] using this
      exact hnc (by
        have ha_eq : a = b⁻¹ * b⁻¹ := by
          have := congrArg (fun x => b⁻¹ * x * b⁻¹) h3; simpa [mul_assoc] using this
        rw [ha_eq]; group)
    · have h3 : a⁻¹ * b⁻¹ * a⁻¹ = 1 := by
        have := congrArg (fun x => b * x * b⁻¹) hsub; simpa [mul_assoc] using this
      exact hnc (by
        have hb_eq : b = a⁻¹ * a⁻¹ := by
          have := congrArg (fun x => a⁻¹ * x * a⁻¹) h3; simpa [mul_assoc] using this
        rw [hb_eq]; group)
    · exact hA1 (by have := congrArg (fun x => b * (a * x * a⁻¹) * b⁻¹) hsub; simpa [mul_assoc] using this)
    · exact case3_orb_5a hS_symm hS_one hno hA hB hA2 hB2 hAB hAB' (by
        have := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) hsub
        simpa [mul_assoc] using this)
    · exact case3_orb_5b hS_symm hS_one hM hno hA hB hA2 hB2 hAB hAB' (by
        have := congrArg (fun x => b⁻¹ * a⁻¹ * x * a * b) hsub
        have h1 : a * a * b * a⁻¹ * b = 1 := by simpa [mul_assoc] using this
        have h2 := congrArg Inv.inv h1
        simpa [mul_inv_rev, mul_assoc] using h2)
    · exact case3_orb_5b hS_symm hS_one hM hno hA hb hA2 hb2 hAb hAb' (by
        have := congrArg (fun x => b⁻¹ * x * b) hsub
        simpa [mul_assoc] using this)
    · exact case3_orb_5a hS_symm hS_one hno hA hb hA2 hb2 hAb hAb' (by
        simpa [mul_assoc] using hsub)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact case3_orb_6b hS_symm hS_one hM hno ha hb ha2 hb2 hab hab' (by
        have := congrArg (fun x => b⁻¹ * a⁻¹ * x * a * b) hsub; simpa [mul_assoc] using this)
    · exact case3_orb_6b hS_symm hS_one hM hno hb ha hb2 ha2 hba hba' (by
        have := congrArg (fun x => a⁻¹ * b⁻¹ * x * b * a) hsub; simpa [mul_assoc] using this)
    · exact case3_orb_6b hS_symm hS_one hM hno ha hb ha2 hb2 hab hab' (by simpa [mul_assoc] using hsub)
    · exact false_of_c4_word hS_symm hS_one hno hA hB ha hb
        (by have := congrArg (fun x => b * x * b⁻¹) hsub; simpa [mul_assoc] using this) hAB1 hBa1
    · exact false_of_c4_word hS_symm hS_one hno hB ha hb hb
        (by have := congrArg (fun x => a * x * a⁻¹) hsub; simpa [mul_assoc] using this) hBa1 hab1
    · exact case3_orb_6a hS_symm hS_one hno hb ha hb2 ha2 hba hba' (by
        have := congrArg (fun x => b⁻¹ * x * b) hsub; simpa [mul_assoc] using this)
    · exact false_of_c4_word hS_symm hS_one hno hb hb ha hB
        (by have := congrArg (fun x => a⁻¹ * x * a) hsub; simpa [mul_assoc] using this) hb2 hba1
    · exact false_of_c4_word hS_symm hS_one hno hb ha hB hA
        (by have := congrArg (fun x => b⁻¹ * x * b) hsub; simpa [mul_assoc] using this) hba1 haB1
    · exact case3_orb_6b hS_symm hS_one hM hno hb ha hb2 ha2 hba hba' (by
        have := congrArg (fun x => a⁻¹ * b⁻¹ * x * b * a) hsub; simpa [mul_assoc] using this)
    · exact case3_orb_6b hS_symm hS_one hM hno ha hb ha2 hb2 hab hab' (by
        have := congrArg (fun x => b⁻¹ * a⁻¹ * x * a * b) hsub; simpa [mul_assoc] using this)
    · exact case3_orb_6b hS_symm hS_one hM hno hb ha hb2 ha2 hba hba' (by simpa [mul_assoc] using hsub)
    · exact false_of_c4_word hS_symm hS_one hno hB hA hb ha
        (by have := congrArg (fun x => a * x * a⁻¹) hsub; simpa [mul_assoc] using this) hBA1 hAb1
    · exact false_of_c4_word hS_symm hS_one hno hA hb ha ha
        (by have := congrArg (fun x => b * x * b⁻¹) hsub; simpa [mul_assoc] using this) hAb1 hba1
    · exact case3_orb_6a hS_symm hS_one hno ha hb ha2 hb2 hab hab' (by
        have := congrArg (fun x => a⁻¹ * x * a) hsub; simpa [mul_assoc] using this)
    · exact false_of_c4_word hS_symm hS_one hno ha ha hb hA
        (by have := congrArg (fun x => b⁻¹ * x * b) hsub; simpa [mul_assoc] using this) ha2 hab1
    · exact false_of_c4_word hS_symm hS_one hno ha hb hA hB
        (by have := congrArg (fun x => a⁻¹ * x * a) hsub; simpa [mul_assoc] using this) hab1 hbA1
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact case3_orb_7b hS_symm hS_one hM hno ha hB ha2 hB2 haB haB' (by
        have h1 := congrArg (fun x => a * x * a⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => a⁻¹ * a⁻¹ * x * a * a) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7b hS_symm hS_one hM hno hb hA hb2 hA2 hbA hbA' (by
        have h1 := congrArg (fun x => b * x * b⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => b⁻¹ * b⁻¹ * x * b * b) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7b hS_symm hS_one hM hno hb hA hb2 hA2 hbA hbA' (by
        have h1 := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => b⁻¹ * b⁻¹ * x * b * b) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hB ha hB2 ha2 hBa hBa' (by
        have h1 := congrArg (fun x => b * b * a * x * a⁻¹ * b⁻¹ * b⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hB ha hB2 ha2 hBa hBa' (by
        have h1 := congrArg (fun x => b * b * a * b⁻¹ * x * b * a⁻¹ * b⁻¹ * b⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hB ha hB2 ha2 hBa hBa' (by
        have h1 := congrArg (fun x => a⁻¹ * b⁻¹ * x * b * a) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hB ha hB2 ha2 hBa hBa' (by
        have h1 := congrArg (fun x => a⁻¹ * x * a) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7b hS_symm hS_one hM hno hB ha hB2 ha2 hBa hBa' (by
        have h1 := congrArg Inv.inv hsub
        have h2 := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) h1
        simpa [mul_inv_rev, mul_assoc] using h2)
    · exact case3_orb_7b hS_symm hS_one hM hno hB ha hB2 ha2 hBa hBa' (by
        have h1 := congrArg (fun x => b * x * b⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => b * b * x * b⁻¹ * b⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7b hS_symm hS_one hM hno ha hB ha2 hB2 haB haB' (by
        have h1 := congrArg (fun x => a * x * a⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => a⁻¹ * a⁻¹ * x * a * a) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7b hS_symm hS_one hM hno ha hB ha2 hB2 haB haB' (by
        have h1 := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => a⁻¹ * a⁻¹ * x * a * a) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hA hb hA2 hb2 hAb hAb' (by
        have h1 := congrArg (fun x => a * a * b * x * b⁻¹ * a⁻¹ * a⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hA hb hA2 hb2 hAb hAb' (by
        have h1 := congrArg (fun x => a * a * b * a⁻¹ * x * a * b⁻¹ * a⁻¹ * a⁻¹) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hA hb hA2 hb2 hAb hAb' (by
        have h1 := congrArg (fun x => b⁻¹ * a⁻¹ * x * a * b) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7a hS_symm hS_one hM hno hA hb hA2 hb2 hAb hAb' (by
        have h1 := congrArg (fun x => b⁻¹ * x * b) hsub
        have h2 := congrArg Inv.inv h1
        have h3 := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) h2
        simpa [mul_inv_rev, mul_assoc] using h3)
    · exact case3_orb_7b hS_symm hS_one hM hno hA hb hA2 hb2 hAb hAb' (by
        have h1 := congrArg Inv.inv hsub
        have h2 := congrArg (fun x => a * a * x * a⁻¹ * a⁻¹) h1
        simpa [mul_inv_rev, mul_assoc] using h2)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact hno_c8_sub [a, b, a⁻¹, b⁻¹, a⁻¹, b⁻¹, a, b] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hab1 | exact hbA1 | exact hAB1 | exact hBA1 | exact hBa1 | exact hba1)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact hno_c8_sub [b, a⁻¹, b⁻¹, a⁻¹, b⁻¹, a, b, b] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hbA1 | exact hAB1 | exact hBA1 | exact hBa1 | exact hab1 | exact hb2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact false_of_c4_word hS_symm hS_one hno hA hB ha hb
        (by have := congrArg (fun x => b * (a * x * a⁻¹) * b⁻¹) hsub; simpa [mul_assoc] using this)
        hAB1 hBa1
    · exact hno_c8_sub [b⁻¹, a⁻¹, b⁻¹, a, b, b, a, b⁻¹] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hBA1 | exact hAB1 | exact hBa1 | exact hab1 | exact hb2 | exact hba1 | exact haB1 | exact hB2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact hno_c8_sub [a⁻¹, b⁻¹, a, b, b, a, b⁻¹, a⁻¹] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hAB1 | exact hBa1 | exact hab1 | exact hb2 | exact hba1 | exact haB1 | exact hBA1 | exact hA2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact hno_c8_sub [b⁻¹, a, b, b, a, b⁻¹, a⁻¹, b⁻¹] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hBa1 | exact hab1 | exact hb2 | exact hba1 | exact haB1 | exact hBA1 | exact hAB1 | exact hB2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact false_of_c4_word hS_symm hS_one hno hb ha hB hA
        (by have := congrArg (fun x => b⁻¹ * (a⁻¹ * x * a) * b) hsub; simpa [mul_assoc] using this)
        hba1 haB1
    · exact hno_c8_sub [b, b, a, b⁻¹, a⁻¹, b⁻¹, a⁻¹, b] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hb2 | exact hba1 | exact haB1 | exact hBA1 | exact hAB1 | exact hAb1)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact hno_c8_sub [b, a, b⁻¹, a⁻¹, b⁻¹, a⁻¹, b, a] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hba1 | exact haB1 | exact hBA1 | exact hAB1 | exact hAb1 | exact hab1)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact hno_c8_sub [a, b⁻¹, a⁻¹, b⁻¹, a⁻¹, b, a, a] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact haB1 | exact hBA1 | exact hAB1 | exact hAb1 | exact hba1 | exact ha2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact false_of_c4_word hS_symm hS_one hno hB hA hb ha
        (by have := congrArg (fun x => a * (b * x * b⁻¹) * a⁻¹) hsub; simpa [mul_assoc] using this)
        hBA1 hAb1
    · exact hno_c8_sub [a⁻¹, b⁻¹, a⁻¹, b, a, a, b, a⁻¹] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hAB1 | exact hBA1 | exact hAb1 | exact hba1 | exact ha2 | exact hab1 | exact hbA1 | exact hA2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact hno_c8_sub [b⁻¹, a⁻¹, b, a, a, b, a⁻¹, b⁻¹] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hBA1 | exact hAb1 | exact hba1 | exact ha2 | exact hab1 | exact hbA1 | exact hAB1 | exact hB2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact hno_c8_sub [a⁻¹, b, a, a, b, a⁻¹, b⁻¹, a⁻¹] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact hAb1 | exact hba1 | exact ha2 | exact hab1 | exact hbA1 | exact hAB1 | exact hBA1 | exact hA2)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)
    · exact false_of_c4_word hS_symm hS_one hno ha hb hA hB
        (by have := congrArg (fun x => a⁻¹ * (b⁻¹ * x * b) * a) hsub; simpa [mul_assoc] using this)
        hab1 hbA1
    · exact hno_c8_sub [a, a, b, a⁻¹, b⁻¹, a⁻¹, b⁻¹, a] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;>
          simp only [cyclicSub, List.append_cons, List.nil_append, List.drop, List.take,
            List.prod_cons, List.prod_nil, mul_one] <;>
          first | exact ha2 | exact hab1 | exact hbA1 | exact hAB1 | exact hBA1 | exact hBa1)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hba | exact haB | exact hBa | exact hAb | exact hbA | exact hAB | exact hBA)

/-! ### Pillar 1, Case 1 (Unconditional All-Order Three Involutions) -/

/-- In Case 1 (`a² = b² = c² = 1`, pairwise distinct), `¬ HasPower` implies NO length-3 word in
`{a, b, c}` equals `1`! -/
lemma case1_no_len3 {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (_hab : a ≠ b) (_hbc : b ≠ c) (_hac : a ≠ c)
    {x y z : G} (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
    (hz : z = a ∨ z = b ∨ z = c) (hxyz : x * y * z = 1) : False := by
  have h1 : ∀ u, (u = a ∨ u = b ∨ u = c) → u ∈ S ∧ u ≠ 1 ∧ u * u = 1 := by
    intro u hu; rcases hu with rfl | rfl | rfl
    · exact ⟨ha, fun h => hS_one (h ▸ ha), ha2⟩
    · exact ⟨hb, fun h => hS_one (h ▸ hb), hb2⟩
    · exact ⟨hc, fun h => hS_one (h ▸ hc), hc2⟩
  obtain ⟨hxS, hx1, hx2⟩ := h1 x hx
  obtain ⟨hyS, _, hy2⟩ := h1 y hy
  obtain ⟨_, hz1, hz2⟩ := h1 z hz
  by_cases hxy : x = y
  · subst hxy; rw [hx2, one_mul] at hxyz; exact hz1 hxyz
  · by_cases hyz : y = z
    · subst hyz; rw [mul_assoc, hy2, mul_one] at hxyz; exact hx1 hxyz
    · have hxy1 : x * y ≠ 1 := fun h => hxy (by
        have := congrArg (fun t => x * t) h; simpa [mul_assoc, hx2] using this.symm)
      have hyx1 : y * x ≠ 1 := fun h => hxy (by
        have := congrArg (fun t => t * x) h; simpa [mul_assoc, hx2] using this)
      have hxy_eq : x * y = z := by
        have := congrArg (fun t => t * z) hxyz; simpa [mul_assoc, hz2] using this
      have hc4 : x * y * x * y = 1 := by
        calc x * y * x * y = (x * y) * (x * y) := by group
          _ = z * z := by rw [hxy_eq]
          _ = 1 := hz2
      exact false_of_c4_word hS_symm hS_one hno hxS hyS hxS hyS hc4 hxy1 hyx1

/-- In Case 1, ANY cyclically reduced length-8 word in `{a, b, c}` with `ws.prod = 1` yields `False`
under `¬ HasPower`! -/
lemma case1_no_len8 {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ws : List G) (hws : ∀ s ∈ ws, s = a ∨ s = b ∨ s = c)
    (hlen : ws.length = 8) (hprod : ws.prod = 1)
    (hred : ∀ i < 8, ws[i % 8]'(by omega) ≠ ws[(i + 1) % 8]'(by omega)) : False := by
  have hS : ∀ s ∈ ws, s ∈ S := by
    intro s hs; rcases hws s hs with rfl | rfl | rfl <;> assumption
  have hinv_ne : ∀ x y : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      x ≠ y → x * y ≠ 1 := by
    intro x y hx hy hne h
    have hx2 : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
    exact hne (by have := congrArg (fun t => x * t) h; simpa [mul_assoc, hx2] using this.symm)
  apply case3_c8_false hS_symm hS_one hno ws hS hlen hprod
  · intro i hi
    have hcs2 : cyclicSub ws i 2 = [ws[i % 8]'(by omega), ws[(i + 1) % 8]'(by omega)] := by
      have hget : ∀ k, k < 2 → (ws ++ ws)[i + k]'(by simp [hlen]; omega) =
          ws[(i + k) % 8]'(by omega) := by
        intro k hk
        by_cases hlt : i + k < 8
        · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
        · rw [List.getElem_append_right (by omega)]
          have hmod : (i + k) % 8 = i + k - 8 := by omega
          simp [hlen, hmod]
      simp only [cyclicSub]
      apply List.ext_getElem
      · simp [hlen]; omega
      · intro k hk1 hk2
        simp only [List.getElem_take, List.getElem_drop]
        have hk2' : k < 2 := by simpa using hk2
        rw [hget k hk2']; interval_cases k <;> rfl
    rw [hcs2, List.prod_cons, List.prod_singleton]
    exact hinv_ne _ _ (hws _ (List.getElem_mem _)) (hws _ (List.getElem_mem _)) (hred i hi)
  · intro i hi h3
    have hcs3 : cyclicSub ws i 3 =
        [ws[i % 8]'(by omega), ws[(i + 1) % 8]'(by omega), ws[(i + 2) % 8]'(by omega)] := by
      have hget : ∀ k, k < 3 → (ws ++ ws)[i + k]'(by simp [hlen]; omega) =
          ws[(i + k) % 8]'(by omega) := by
        intro k hk
        by_cases hlt : i + k < 8
        · rw [List.getElem_append_left (by omega), Nat.mod_eq_of_lt hlt]
        · rw [List.getElem_append_right (by omega)]
          have hmod : (i + k) % 8 = i + k - 8 := by omega
          simp [hlen, hmod]
      simp only [cyclicSub]
      apply List.ext_getElem
      · simp [hlen]; omega
      · intro k hk1 hk2
        simp only [List.getElem_take, List.getElem_drop]
        have hk3 : k < 3 := by simpa using hk2
        rw [hget k hk3]; interval_cases k <;> rfl
    rw [hcs3, List.prod_cons, List.prod_cons, List.prod_singleton] at h3
    exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
      (hws _ (List.getElem_mem _)) (hws _ (List.getElem_mem _)) (hws _ (List.getElem_mem _))
      (by simpa [mul_assoc] using h3)

/-- Helper: `(a * b)^4 = 1` yields `False` in Case 1 under `¬ HasPower`. -/
lemma case1_no_ab4 {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h4 : a * b * a * b * a * b * a * b = 1) : False := by
  exact case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
    [a, b, a, b, a, b, a, b] (by intro s hs; simp at hs; tauto) rfl
    (by simpa [mul_assoc] using h4)
    (by intro i hi; interval_cases i <;> simp <;> first | exact hab | exact hab.symm)

/-- Case 1 Hexagonal Grid Orbit: `a * b * c * a * b * c = 1` yields `False` under `¬ HasPower`. -/
lemma case1_orb_abcabc {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hhex : a * b * c * a * b * c = 1) : False := by
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have hxy : (a * b) * (b * c) = (b * c) * (a * b) := by
    have h7 := congrArg (fun t => a * t * a) hhex
    have h8 : b * c * a * b * c * a = 1 := by simpa [mul_assoc, ha2] using h7
    have h9 := congrArg (fun t => t * a * c) h8
    have h2 : a * c = b * c * a * b := by simpa [mul_assoc, ha2, hc2] using h9.symm
    calc (a * b) * (b * c) = a * (b * b) * c := by group
      _ = a * c := by rw [hb2, mul_one]
      _ = b * c * a * b := h2
      _ = (b * c) * (a * b) := by group
  let ws : List G := [a, b, a, b, a, b, c, a, c, a, b, c, b, a, b, c]
  have hws_abc : ∀ s ∈ ws, s = a ∨ s = b ∨ s = c := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; rcases hws_abc s hs with rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    let x := a * b
    let y := b * c
    have hx_inv : x⁻¹ = b * a := by
      apply inv_eq_of_mul_eq_one_right; simp [x, mul_assoc, ha2, hb2]
    have hxy_val : x * y = a * c := by simp [x, y, mul_assoc, hb2]
    have hxy_inv : (x * y)⁻¹ = c * a := by
      rw [hxy_val]; apply inv_eq_of_mul_eq_one_right; simp [mul_assoc, ha2, hc2]
    have hcomm : x * y = y * x := hxy
    have h1 : x * x * x * (x * y)⁻¹ * (x * y)⁻¹ * y * x⁻¹ * y = 1 := by
      have hcomm1 : y * x⁻¹ = x⁻¹ * y := by
        calc y * x⁻¹ = x⁻¹ * (x * y) * x⁻¹ := by group
          _ = x⁻¹ * (y * x) * x⁻¹ := by rw [hcomm]
          _ = x⁻¹ * y := by group
      have hcomm2 : x * y⁻¹ = y⁻¹ * x := by
        calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
          _ = y⁻¹ * (x * y) * y⁻¹ := by rw [hcomm]
          _ = y⁻¹ * x := by group
      have hcomm3 : x⁻¹ * y⁻¹ = y⁻¹ * x⁻¹ := by
        have := congrArg Inv.inv hcomm; simpa [mul_inv_rev] using this.symm
      calc x * x * x * (x * y)⁻¹ * (x * y)⁻¹ * y * x⁻¹ * y
          = x * x * x * (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) * y * x⁻¹ * y := by simp [mul_inv_rev]
        _ = x * x * (x * y⁻¹) * x⁻¹ * y⁻¹ * x⁻¹ * y * x⁻¹ * y := by group
        _ = x * x * (y⁻¹ * x) * x⁻¹ * y⁻¹ * x⁻¹ * y * x⁻¹ * y := by rw [hcomm2]
        _ = x * x * y⁻¹ * y⁻¹ * x⁻¹ * (y * x⁻¹) * y := by group
        _ = x * x * y⁻¹ * y⁻¹ * x⁻¹ * (x⁻¹ * y) * y := by rw [hcomm1]
        _ = x * x * y⁻¹ * (y⁻¹ * x⁻¹) * x⁻¹ * y * y := by group
        _ = x * x * y⁻¹ * (x⁻¹ * y⁻¹) * x⁻¹ * y * y := by rw [← hcomm3]
        _ = x * (x * y⁻¹) * x⁻¹ * (y⁻¹ * x⁻¹) * y * y := by group
        _ = x * (y⁻¹ * x) * x⁻¹ * (x⁻¹ * y⁻¹) * y * y := by rw [hcomm2, ← hcomm3]
        _ = (x * y⁻¹) * x⁻¹ * y := by group
        _ = (y⁻¹ * x) * x⁻¹ * y := by rw [hcomm2]
        _ = 1 := by group
    have hrew : ws.prod = x * x * x * (x * y)⁻¹ * (x * y)⁻¹ * y * x⁻¹ * y := by
      simp only [ws, List.prod_cons, List.prod_nil, mul_one, x, y, hx_inv, hxy_inv]
      group
    rw [hrew, h1]
  have hab1 : a * b ≠ 1 := fun h => hab (by have := congrArg (fun t => a * t) h; simpa [mul_assoc, ha2] using this.symm)
  have hba1 : b * a ≠ 1 := fun h => hab (by have := congrArg (fun t => t * a) h; simpa [mul_assoc, ha2] using this)
  have hbc1 : b * c ≠ 1 := fun h => hbc (by have := congrArg (fun t => b * t) h; simpa [mul_assoc, hb2] using this.symm)
  have hcb1 : c * b ≠ 1 := fun h => hbc (by have := congrArg (fun t => t * b) h; simpa [mul_assoc, hb2] using this)
  have hac1 : a * c ≠ 1 := fun h => hac (by have := congrArg (fun t => a * t) h; simpa [mul_assoc, ha2] using this.symm)
  have hca1 : c * a ≠ 1 := fun h => hac (by have := congrArg (fun t => t * a) h; simpa [mul_assoc, ha2] using this)
  have ha1 : a ≠ 1 := fun h => hS_one (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hc1 : c ≠ 1 := fun h => hS_one (h ▸ hc)
  have hhex_c8 : ∀ (w8 : List G), w8.length = 8 →
      (∀ s ∈ w8, s = a ∨ s = b ∨ s = c) → w8.prod = 1 →
      (∀ k < 8, w8[k % 8]'(by omega) ≠ w8[(k + 1) % 8]'(by omega)) → False :=
    fun w8 hl hS' hp hr => case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac w8 hS' hl hp hr
  have h1 : a * b * c = c * b * a := by
    have := congrArg (fun t => t * c * b * a) hhex; simpa [mul_assoc, ha2, hb2, hc2] using this
  have h2 : b * c * a = a * c * b := by
    have := congrArg (fun t => a * t * a) hhex
    have h3 : b * c * a * b * c * a = 1 := by simpa [mul_assoc, ha2] using this
    have h4 := congrArg (fun t => t * a * c * b) h3; simpa [mul_assoc, ha2, hb2, hc2] using h4
  have h3 : c * a * b = b * a * c := by
    have := congrArg (fun t => b * a * t * c) hhex; simpa [mul_assoc, ha2, hb2, hc2] using this
  obtain ⟨d, i, hd1, hd8, hi, hsub⟩ :=
    exists_cyclicSub_of_not_hasPower hS_symm hS_one hno 4 (by omega) ws hws rfl hprod
  simp only [ws, List.length_cons, List.length_nil] at hd8 hi
  interval_cases d
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact ha1 hsub | exact hb1 hsub | exact hc1 hsub
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact hab1 hsub | exact hba1 hsub | exact hbc1 hsub | exact hcb1 hsub |
        exact hac1 hsub | exact hca1 hsub
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (by simp) (by simp) (by simp) (by simpa [mul_assoc] using hsub)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      exact false_of_c4_word hS_symm hS_one hno
        (by assumption) (by assumption) (by assumption) (by assumption)
        (by simpa [mul_assoc] using hsub)
        (by first | exact hab1 | exact hba1 | exact hbc1 | exact hcb1 | exact hac1 | exact hca1)
        (by first | exact hab1 | exact hba1 | exact hbc1 | exact hcb1 | exact hac1 | exact hca1)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    all_goals
      first
      | exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
          (by simp) (by simp) (by simp)
          (by first
              | (have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this)
              | (have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this)
              | (have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this))
      | (have h4 : a * b * a * b * a * b * a * b = 1 := by
           have heq : a * b * a * b = c := by
             have := congrArg (fun t => t * c) hsub; simpa [mul_assoc, hc2] using this
           calc a * b * a * b * a * b * a * b = (a * b * a * b) * (a * b * a * b) := by group
             _ = c * c := by rw [heq]
             _ = 1 := hc2
         exact case1_no_ab4 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac h4)
      | (have h4 : b * a * b * a * b * a * b * a = 1 := by
           have heq : b * a * b * a = c := by
             have := congrArg (fun t => c * t) hsub; simpa [mul_assoc, hc2] using this.symm
           calc b * a * b * a * b * a * b * a = (b * a * b * a) * (b * a * b * a) := by group
             _ = c * c := by rw [heq]
             _ = 1 := hc2
         exact case1_no_ab4 hS_symm hS_one hno hb ha hc hb2 ha2 hc2 hab.symm hac hbc h4)
      | (have h4 : a * c * a * c * a * c * a * c = 1 := by
           have heq : a * c * a * c = b := by
             first
             | (have := congrArg (fun t => t * b) hsub; simpa [mul_assoc, hb2] using this)
             | (have := congrArg (fun t => b * t) hsub; simpa [mul_assoc, hb2] using this.symm)
           calc a * c * a * c * a * c * a * c = (a * c * a * c) * (a * c * a * c) := by group
             _ = b * b := by rw [heq]
             _ = 1 := hb2
         exact case1_no_ab4 hS_symm hS_one hno ha hc hb ha2 hc2 hb2 hac hbc.symm hab h4)
      | (have h4 : c * a * c * a * c * a * c * a = 1 := by
           have heq : c * a * c * a = b := by
             first
             | (have := congrArg (fun t => t * b) hsub; simpa [mul_assoc, hb2] using this)
             | (have := congrArg (fun t => b * t) hsub; simpa [mul_assoc, hb2] using this.symm)
           calc c * a * c * a * c * a * c * a = (c * a * c * a) * (c * a * c * a) := by group
             _ = b * b := by rw [heq]
             _ = 1 := hb2
         exact case1_no_ab4 hS_symm hS_one hno hc ha hb hc2 ha2 hb2 hac.symm hab hbc.symm h4)
      | (have h4 : b * c * b * c * b * c * b * c = 1 := by
           have heq : b * c * b * c = a := by
             first
             | (have := congrArg (fun t => t * a) hsub; simpa [mul_assoc, ha2] using this)
             | (have := congrArg (fun t => a * t) hsub; simpa [mul_assoc, ha2] using this.symm)
           calc b * c * b * c * b * c * b * c = (b * c * b * c) * (b * c * b * c) := by group
             _ = a * a := by rw [heq]
             _ = 1 := ha2
         exact case1_no_ab4 hS_symm hS_one hno hb hc ha hb2 hc2 ha2 hbc hac.symm hab.symm h4)
      | (have h4 : c * b * c * b * c * b * c * b = 1 := by
           have heq : c * b * c * b = a := by
             first
             | (have := congrArg (fun t => t * a) hsub; simpa [mul_assoc, ha2] using this)
             | (have := congrArg (fun t => a * t) hsub; simpa [mul_assoc, ha2] using this.symm)
           calc c * b * c * b * c * b * c * b = (c * b * c * b) * (c * b * c * b) := by group
             _ = a * a := by rw [heq]
             _ = 1 := ha2
         exact case1_no_ab4 hS_symm hS_one hno hc hb ha hc2 hb2 ha2 hbc.symm hab.symm hac.symm h4)
      | (exact hb1 (by
          have h' : (a * b * c) * a * c = 1 := by simpa [mul_assoc] using hsub
          rw [h1] at h'; have := congrArg (fun t => c * t * c) h'; simpa [mul_assoc, ha2, hc2] using this))
      | (exact hc1 (by
          have h' : a * (b * c * a) * b = 1 := by simpa [mul_assoc] using hsub
          rw [h2] at h'; have := congrArg (fun t => b * t * b) h'; simpa [mul_assoc, ha2, hb2] using this))
      | (exact ha1 (by
          have h' : (c * a * b) * c * b = 1 := by simpa [mul_assoc] using hsub
          rw [h3] at h'; have := congrArg (fun t => b * t * b) h'; simpa [mul_assoc, hb2, hc2] using this))
      | (exact hb1 (by
          have h' : c * (a * b * c) * a = 1 := by simpa [mul_assoc] using hsub
          rw [h1] at h'; have := congrArg (fun t => a * t * a) h'; simpa [mul_assoc, ha2, hc2] using this))
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · have h8 : [a, b, a, b, c, b, a, c].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have hab3 : a * b * a * b = b * a := by
          have := congrArg (fun t => t * b * a) hsub; simpa [mul_assoc, ha2, hb2] using this
        calc a * (b * (a * (b * (c * (b * (a * c))))))
            = (a * b * a * b) * (c * b * a) * c := by group
          _ = (b * a) * (a * b * c) * c := by rw [hab3, ← h1]
          _ = 1 := by simp [mul_assoc, ha2, hb2, hc2]
      exact hhex_c8 [a, b, a, b, c, b, a, c] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · have h8 : [c, a, b, c, b, a, c, a].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have hc_eq : c = b * a * b * a * b := by
          have := congrArg (fun t => t * c) hsub; simpa [mul_assoc, hc2] using this.symm
        rw [hc_eq]; simp [mul_assoc, ha2, hb2]
      exact hhex_c8 [c, a, b, c, b, a, c, a] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · exact false_of_c4_word hS_symm hS_one hno hb ha hb hc
        (by have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this) hba1 hab1
    · have hc4 : b * c * b * c = 1 := by
        have h' : b * (a * b * c) * a * c = 1 := by simpa [mul_assoc] using hsub
        rw [h1] at h'; simpa [mul_assoc, ha2] using h'
      exact false_of_c4_word hS_symm hS_one hno hb hc hb hc hc4 hbc1 hcb1
    · have hc4 : c * b * c * a = 1 := by
        have h' : (a * b * c) * a * c * a = 1 := by simpa [mul_assoc] using hsub
        rw [h1] at h'; simpa [mul_assoc, ha2] using h'
      exact false_of_c4_word hS_symm hS_one hno hc hb hc ha hc4 hcb1 hbc1
    · exact false_of_c4_word hS_symm hS_one hno hc ha hc ha
        (by have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this) hca1 hac1
    · exact false_of_c4_word hS_symm hS_one hno ha hc ha hb
        (by have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this) hac1 hca1
    · have hc4 : a * b * a * b = 1 := by
        have h' : a * (c * a * b) * c * b = 1 := by simpa [mul_assoc] using hsub
        rw [h3] at h'; simpa [mul_assoc, hc2] using h'
      exact false_of_c4_word hS_symm hS_one hno ha hb ha hb hc4 hab1 hba1
    · have hc4 : b * a * b * a = 1 := by
        have h' : (c * a * b) * c * b * a = 1 := by simpa [mul_assoc] using hsub
        rw [h3] at h'; simpa [mul_assoc, hc2] using h'
      exact false_of_c4_word hS_symm hS_one hno hb ha hb ha hc4 hba1 hab1
    · have h8 : [c, a, b, c, b, a, c, a].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have h' : (a * b * c) * b * a * b = 1 := by simpa [mul_assoc] using hsub
        rw [h1] at h'
        have hc_eq : c = b * a * b * a * b := by
          have := congrArg (fun t => c * t) h'; simpa [mul_assoc, hc2] using this.symm
        rw [hc_eq]; simp [mul_assoc, ha2, hb2]
      exact hhex_c8 [c, a, b, c, b, a, c, a] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · have h8 : [a, b, c, a, c, b, a, b].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have h' : b * c * b * (a * b * c) = 1 := by simpa [mul_assoc] using hsub
        rw [h1] at h'
        have ha_eq : a = b * c * b * c * b := by
          have := congrArg (fun t => t * a) h'; simpa [mul_assoc, ha2] using this.symm
        rw [ha_eq]; simp [mul_assoc, hb2, hc2]
      exact hhex_c8 [a, b, c, a, c, b, a, b] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · have hc4 : c * b * c * b = 1 := by
        have h' : c * b * (a * b * c) * a = 1 := by simpa [mul_assoc] using hsub
        rw [h1] at h'; simpa [mul_assoc, ha2] using h'
      exact false_of_c4_word hS_symm hS_one hno hc hb hc hb hc4 hcb1 hbc1
    · exact false_of_c4_word hS_symm hS_one hno ha hb hc ha
        (by have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this) hab1 hbc1
    · have h' : (a * b * c) * a * b * a = 1 := by simpa [mul_assoc] using hsub
      rw [h1] at h'; simp [mul_assoc, ha2, hb2] at h'; exact hca1 h'
    · exact false_of_c4_word hS_symm hS_one hno hc ha hb ha
        (by have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this) hca1 hab1
    · have h8 : [c, b, a, c, a, b, c, b].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have hc_eq : c = a * b * a * b * a := by
          have := congrArg (fun t => c * t) hsub; simpa [mul_assoc, hc2] using this.symm
        rw [hc_eq]; simp [mul_assoc, ha2, hb2]
      exact hhex_c8 [c, b, a, c, a, b, c, b] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · have hc_eq : c = b * a * b * a * b * a := by
        have := congrArg (fun t => t * c) hsub; simpa [mul_assoc, hc2] using this.symm
      have hc4 : a * c * a * c = 1 := by
        have haca : a * c * a = c := by
          have hinv : c = a * b * a * b * a * b := by
            have := congrArg Inv.inv hc_eq; simpa [mul_inv_rev, ha_inv, hb_inv, hc_inv, mul_assoc] using this
          rw [hinv]; simp [mul_assoc, ha2, hb2, ← hc_eq]
        calc a * c * a * c = (a * c * a) * c := by group
          _ = c * c := by rw [haca]
          _ = 1 := hc2
      exact false_of_c4_word hS_symm hS_one hno ha hc ha hc hc4 hac1 hca1
    · have h' : b * a * b * a * (b * c * a) = 1 := by simpa [mul_assoc] using hsub
      rw [h2] at h'
      have h3' : a * b * c = 1 := by
        have := congrArg (fun t => b * t * b) h'; simpa [mul_assoc, ha2, hb2] using this
      exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h3'
    · have h4 : a * b * a * b * a * b * a * b = 1 := by
        have heq : a * b * a * b = c * a * c := by
          have := congrArg (fun t => t * c * a * c) hsub; simpa [mul_assoc, ha2, hc2] using this
        calc a * b * a * b * a * b * a * b = (a * b * a * b) * (a * b * a * b) := by group
          _ = (c * a * c) * (c * a * c) := by rw [heq]
          _ = 1 := by simp [mul_assoc, ha2, hc2]
      exact case1_no_ab4 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac h4
    · have h' : b * (a * b * c) * a * c * a = 1 := by simpa [mul_assoc] using hsub
      rw [h1] at h'
      have h4 : b * c * b * c * b * c * b * c = 1 := by
        have heq : b * c * b * c = a := by
          have := congrArg (fun t => t * a) h'; simpa [mul_assoc, ha2] using this
        calc b * c * b * c * b * c * b * c = (b * c * b * c) * (b * c * b * c) := by group
          _ = a * a := by rw [heq]
          _ = 1 := ha2
      exact case1_no_ab4 hS_symm hS_one hno hb hc ha hb2 hc2 ha2 hbc hac.symm hab.symm h4
    · have h' : (a * b * c) * a * c * a * b = 1 := by simpa [mul_assoc] using hsub
      rw [h1] at h'
      have h'' : c * b * (c * a * b) = 1 := by simpa [mul_assoc, ha2] using h'
      rw [h3] at h''
      exact ha1 (by have := congrArg (fun t => c * t * c) h''; simpa [mul_assoc, hb2, hc2] using this)
    · have h' : (b * c * a) * c * a * b * c = 1 := by simpa [mul_assoc] using hsub
      rw [h2] at h'
      have h'' : a * c * b * (c * a * b) * c = 1 := by simpa [mul_assoc] using h'
      rw [h3] at h''
      exact hc1 (by have := congrArg (fun t => a * t * a) h''; simpa [mul_assoc, ha2, hb2, hc2] using this)
    · have h' : c * a * (c * a * b) * c * b = 1 := by simpa [mul_assoc] using hsub
      rw [h3] at h'
      have h4 : a * b * a * b * a * b * a * b = 1 := by
        have heq : a * b * a * b = c := by
          have := congrArg (fun t => c * t) h'; simpa [mul_assoc, hc2] using this.symm
        calc a * b * a * b * a * b * a * b = (a * b * a * b) * (a * b * a * b) := by group
          _ = c * c := by rw [heq]
          _ = 1 := hc2
      exact case1_no_ab4 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac h4
    · have h' : c * a * b * c * b = 1 := by
        have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this
      have h'' : (c * a * b) * c * b = 1 := by simpa [mul_assoc] using h'
      rw [h3] at h''
      exact ha1 (by have := congrArg (fun t => b * t * b) h''; simpa [mul_assoc, hb2, hc2] using this)
    · have h' : (c * a * b) * c * b * a * b = 1 := by simpa [mul_assoc] using hsub
      rw [h3] at h'
      exact hb1 (by
        have := congrArg (fun t => a * (b * t * b) * a) h'; simpa [mul_assoc, ha2, hb2, hc2] using this)
    · have h' : (a * b * c) * b * a * b * c = 1 := by simpa [mul_assoc] using hsub
      rw [h1] at h'
      exact hb1 (by
        have := congrArg (fun t => a * (b * (c * t * c) * b) * a) h'; simpa [mul_assoc, ha2, hb2, hc2] using this)
    · have h' : b * c * b * a * (b * c * a) = 1 := by simpa [mul_assoc] using hsub
      rw [h2] at h'
      exact hb1 (by
        have := congrArg (fun t => c * (b * t * b) * c) h'; simpa [mul_assoc, ha2, hb2, hc2] using this)
    · have h' : c * b * (a * b * c) * a * b = 1 := by simpa [mul_assoc] using hsub
      rw [h1] at h'
      exact hb1 (by
        have := congrArg (fun t => c * t * c) h'; simpa [mul_assoc, ha2, hb2, hc2] using this)
    · have h' : b * (a * b * c) * a * b * a = 1 := by simpa [mul_assoc] using hsub
      rw [h1] at h'
      exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
        (by simpa [mul_assoc, ha2, hb2] using h')
    · have h' : (a * b * c) * a * b * a * b = 1 := by simpa [mul_assoc] using hsub
      rw [h1] at h'
      exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by simpa [mul_assoc, ha2, hb2] using h')
    · have h' : (b * c * a) * b * a * b * a = 1 := by simpa [mul_assoc] using hsub
      rw [h2] at h'
      exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by have := congrArg (fun t => a * t * a) h'; simpa [mul_assoc, ha2, hb2] using this)
    · have hc_eq : c = b * a * b * a * b * a := by
        have := congrArg (fun t => c * t) hsub; simpa [mul_assoc, hc2] using this.symm
      have hc4 : a * c * a * c = 1 := by
        have haca : a * c * a = c := by
          have hinv : c = a * b * a * b * a * b := by
            have := congrArg Inv.inv hc_eq; simpa [mul_inv_rev, ha_inv, hb_inv, hc_inv, mul_assoc] using this
          rw [hinv]; simp [mul_assoc, ha2, hb2, ← hc_eq]
        calc a * c * a * c = (a * c * a) * c := by group
          _ = c * c := by rw [haca]
          _ = 1 := hc2
      exact false_of_c4_word hS_symm hS_one hno ha hc ha hc hc4 hac1 hca1
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact hhex_c8 [a, b, a, b, a, b, c, a] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=1: b a b a b c a c (cyclically reduced len 8!)
      exact hhex_c8 [b, a, b, a, b, c, a, c] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=2: a b a b c a c a => a*a cancels => b a b c a c = 1 => b c b c = 1 (C4!)
      have h' : b * (a * b * c) * a * c = 1 := by
        have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this
      rw [h1] at h'
      exact false_of_c4_word hS_symm hS_one hno hb hc hb hc
        (by simpa [mul_assoc, ha2] using h') hbc1 hcb1
    · -- i=3: b a b c a c a b => b*b cancels => a b c a c a = 1 => c b c a = 1 (C4!)
      have h' : (a * b * c) * a * c * a = 1 := by
        have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this
      rw [h1] at h'
      exact false_of_c4_word hS_symm hS_one hno hc hb hc ha
        (by simpa [mul_assoc, ha2] using h') hcb1 hbc1
    · -- i=4: a b c a c a b c (cyclically reduced len 8!)
      exact hhex_c8 [a, b, c, a, c, a, b, c] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=5: b c a c a b c b => b*b cancels => c a c a b c = 1 => c*c cancels => a c a b = 1 (C4!)
      exact false_of_c4_word hS_symm hS_one hno ha hc ha hb
        (by have := congrArg (fun t => c * (b * t * b) * c) hsub
            simpa [mul_assoc, hb2, hc2] using this) hac1 hca1
    · -- i=6: c a c a b c b a (cyclically reduced len 8!)
      exact hhex_c8 [c, a, c, a, b, c, b, a] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=7: a c a b c b a b (cyclically reduced len 8!)
      exact hhex_c8 [a, c, a, b, c, b, a, b] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=8: c a b c b a b c => c*c cancels => a b c b a b = 1 => c b a b a b = 1 => c = babab => C8!
      have h' : (a * b * c) * b * a * b = 1 := by
        have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this
      rw [h1] at h'
      have hc_eq : c = b * a * b * a * b := by
        have := congrArg (fun t => c * t) h'; simpa [mul_assoc, hc2] using this.symm
      have h8 : [c, a, b, c, b, a, c, a].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        rw [hc_eq]; simp [mul_assoc, ha2, hb2]
      exact hhex_c8 [c, a, b, c, b, a, c, a] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=9: a b c b a b c a => a*a cancels => b c b (a b c) = 1 => a = bcbcb => C8!
      have h' : b * c * b * (a * b * c) = 1 := by
        have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this
      rw [h1] at h'
      have ha_eq : a = b * c * b * c * b := by
        have := congrArg (fun t => t * a) h'; simpa [mul_assoc, ha2] using this.symm
      have h8 : [a, b, c, a, c, b, a, b].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        rw [ha_eq]; simp [mul_assoc, hb2, hc2]
      exact hhex_c8 [a, b, c, a, c, b, a, b] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=10: b c b a b c a b => b*b cancels => c b (a b c) a = 1 => c b c b = 1 (C4!)
      have h' : c * b * (a * b * c) * a = 1 := by
        have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this
      rw [h1] at h'
      exact false_of_c4_word hS_symm hS_one hno hc hb hc hb
        (by simpa [mul_assoc, ha2] using h') hcb1 hbc1
    · -- i=11: c b a b c a b a (cyclically reduced len 8!)
      exact hhex_c8 [c, b, a, b, c, a, b, a] rfl (by intro s hs; simp at hs; tauto)
        (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=12: b a b c a b a b => b*b cancels => (a b c) a b a = 1 => c a = 1!
      have h' : (a * b * c) * a * b * a = 1 := by
        have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this
      rw [h1] at h'; simp [mul_assoc, ha2, hb2] at h'; exact hca1 h'
    · -- i=13: a b c a b a b a => a*a cancels => b c a b a b = 1 => b*b cancels => c a b a = 1 (C4!)
      exact false_of_c4_word hS_symm hS_one hno hc ha hb ha
        (by have := congrArg (fun t => b * (a * t * a) * b) hsub
            simpa [mul_assoc, ha2, hb2] using this) hca1 hab1
    · -- i=14: b c a b a b a b => b*b cancels => c a b a b a = 1 => c = ababa => C8!
      have h' : c * a * b * a * b * a = 1 := by
        have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this
      have hc_eq : c = a * b * a * b * a := by
        have := congrArg (fun t => c * t) h'; simpa [mul_assoc, hc2] using this.symm
      have h8 : [c, b, a, c, a, b, c, b].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        rw [hc_eq]; simp [mul_assoc, ha2, hb2]
      exact hhex_c8 [c, b, a, c, a, b, c, b] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)
    · -- i=15: c a b a b a b c => c*c cancels => (a b)^3 = 1 => a b a b c b a c = 1 (C8!)
      have h' : a * b * a * b * a * b = 1 := by
        have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this
      have hab3 : a * b * a * b = b * a := by
        have := congrArg (fun t => t * b * a) h'; simpa [mul_assoc, ha2, hb2] using this
      have h8 : [a, b, a, b, c, b, a, c].prod = 1 := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        calc a * (b * (a * (b * (c * (b * (a * c))))))
            = (a * b * a * b) * (c * b * a) * c := by group
          _ = (b * a) * (a * b * c) * c := by rw [hab3, ← h1]
          _ = 1 := by simp [mul_assoc, ha2, hb2, hc2]
      exact hhex_c8 [a, b, a, b, c, b, a, c] rfl (by intro s hs; simp at hs; tauto) h8
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)

/-- Case 1 Core Lemma: Under `IsMetabelian G` and `¬ HasPower`, the length-16 identity
`W₁(a, b, c) = [a, b] * (c*a*b*c) * [a, b]⁻¹ * (c*a*b*c)⁻¹ = 1` forces `a * c * a = b * c * b`. -/
lemma case1_W1_forces_aca_eq_bcb {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) (hno : ¬ HasPower (CayleyGraph G S hS_symm hS_one))
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    a * c * a = b * c * b := by
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have ha1 : a ≠ 1 := fun h => hS_one (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => hS_one (h ▸ hb)
  have hc1 : c ≠ 1 := fun h => hS_one (h ▸ hc)
  have hab1 : a * b ≠ 1 := fun h => hab (by have := congrArg (fun t => a * t) h; simpa [mul_assoc, ha2] using this.symm)
  have hba1 : b * a ≠ 1 := fun h => hab (by have := congrArg (fun t => t * a) h; simpa [mul_assoc, ha2] using this)
  have hbc1 : b * c ≠ 1 := fun h => hbc (by have := congrArg (fun t => b * t) h; simpa [mul_assoc, hb2] using this.symm)
  have hcb1 : c * b ≠ 1 := fun h => hbc (by have := congrArg (fun t => t * b) h; simpa [mul_assoc, hb2] using this)
  have hac1 : a * c ≠ 1 := fun h => hac (by have := congrArg (fun t => a * t) h; simpa [mul_assoc, ha2] using this.symm)
  have hca1 : c * a ≠ 1 := fun h => hac (by have := congrArg (fun t => t * a) h; simpa [mul_assoc, ha2] using this)
  let ws : List G := [a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c]
  have hws_abc : ∀ s ∈ ws, s = a ∨ s = b ∨ s = c := by
    intro s hs; simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hws : ∀ s ∈ ws, s ∈ S := by
    intro s hs; rcases hws_abc s hs with rfl | rfl | rfl <;> assumption
  have hprod : ws.prod = 1 := by
    have hcomm1 : gcomm a b * gcomm (a * b)⁻¹ c = gcomm (a * b)⁻¹ c * gcomm a b :=
      hM a b (a * b)⁻¹ c
    have hcomm2 : gcomm a b * (a * b) = (a * b) * gcomm a b := by
      simp only [gcomm, ha_inv, hb_inv]; group
    have hcab : c * a * b * c = (a * b) * gcomm (a * b)⁻¹ c := by
      simp only [gcomm, hc_inv, mul_inv_rev, ha_inv, hb_inv, inv_inv]
      simp [mul_assoc, ha2, hb2]
    have hcomm_all : gcomm a b * (c * a * b * c) = (c * a * b * c) * gcomm a b := by
      rw [hcab, ← mul_assoc, hcomm2, mul_assoc, hcomm1, ← mul_assoc]
    have h1 : gcomm a b * (c * a * b * c) * (gcomm a b)⁻¹ * (c * a * b * c)⁻¹ = 1 := by
      rw [hcomm_all]; group
    have hinv_cab : (c * a * b * c)⁻¹ = c * b * a * c := by
      apply inv_eq_of_mul_eq_one_right; simp [mul_assoc, ha2, hb2, hc2]
    have hinv_ab : (gcomm a b)⁻¹ = b * a * b * a := by
      simp only [gcomm, ha_inv, hb_inv, mul_inv_rev, mul_assoc]
    rw [hinv_cab, hinv_ab] at h1
    simp only [gcomm, ha_inv, hb_inv] at h1
    simpa only [ws, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using h1
  have horb_ababc : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x ≠ z → x * y * x * y * z = 1 → False := by
    intro x y z hx hy hz hxy hyz hxz hrel
    have hxS : x ∈ S := by rcases hx with rfl | rfl | rfl <;> assumption
    have hyS : y ∈ S := by rcases hy with rfl | rfl | rfl <;> assumption
    have hzS : z ∈ S := by rcases hz with rfl | rfl | rfl <;> assumption
    have hx2 : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
    have hy2 : y * y = 1 := by rcases hy with rfl | rfl | rfl <;> assumption
    have hz2 : z * z = 1 := by rcases hz with rfl | rfl | rfl <;> assumption
    have heq : x * y * x * y = z := by
      have := congrArg (fun t => t * z) hrel; simpa [mul_assoc, hz2] using this
    exact case1_no_ab4 hS_symm hS_one hno hxS hyS hzS hx2 hy2 hz2 hxy hyz hxz (by
      calc x * y * x * y * x * y * x * y = (x * y * x * y) * (x * y * x * y) := by group
        _ = z * z := by rw [heq]
        _ = 1 := hz2)
  have horb_ababac : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x ≠ z → x * y * x * y * x * z = 1 → False := by
    intro x y z hx hy hz hxy hyz hxz hrel
    have hxS : x ∈ S := by rcases hx with rfl | rfl | rfl <;> assumption
    have hyS : y ∈ S := by rcases hy with rfl | rfl | rfl <;> assumption
    have hzS : z ∈ S := by rcases hz with rfl | rfl | rfl <;> assumption
    have hx2 : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
    have hy2 : y * y = 1 := by rcases hy with rfl | rfl | rfl <;> assumption
    have hz2 : z * z = 1 := by rcases hz with rfl | rfl | rfl <;> assumption
    have hz_eq : z = x * y * x * y * x := by
      have := congrArg (fun t => t * z) hrel; simpa [mul_assoc, hz2] using this.symm
    have h8 : [z, x, y, z, y, x, z, x].prod = 1 := by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [hz_eq]; simp [mul_assoc, hx2, hy2]
    exact case1_no_len8 hS_symm hS_one hno hxS hyS hzS hx2 hy2 hz2 hxy hyz hxz
      [z, x, y, z, y, x, z, x] (by intro s hs; simp at hs; tauto) rfl h8
      (by intro k hk; interval_cases k <;> simp <;>
        first | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm | exact hxz | exact hxz.symm)
  have horb_abababc : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x ≠ z → x * y * x * y * x * y * z = 1 → False := by
    intro x y z hx hy hz hxy hyz hxz hrel
    have hxS : x ∈ S := by rcases hx with rfl | rfl | rfl <;> assumption
    have hzS : z ∈ S := by rcases hz with rfl | rfl | rfl <;> assumption
    have hx2 : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
    have hy2 : y * y = 1 := by rcases hy with rfl | rfl | rfl <;> assumption
    have hz2 : z * z = 1 := by rcases hz with rfl | rfl | rfl <;> assumption
    have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
    have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy2
    have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
    have hz_eq : z = y * x * y * x * y * x := by
      have := congrArg (fun t => t * z) hrel; simpa [mul_assoc, hz2] using this.symm
    have hz_eq2 : z = x * y * x * y * x * y := by
      have := congrArg Inv.inv hz_eq; simpa [mul_inv_rev, hx_inv, hy_inv, hz_inv, mul_assoc] using this
    have hxz1 : x * z ≠ 1 := fun h => hxz (by have := congrArg (fun t => x * t) h; simpa [mul_assoc, hx2] using this.symm)
    have hzx1 : z * x ≠ 1 := fun h => hxz (by have := congrArg (fun t => t * x) h; simpa [mul_assoc, hx2] using this)
    have hc4 : x * z * x * z = 1 := by
      have h1 : x * z * x = z := by rw [hz_eq2]; simp [mul_assoc, hx2, hy2, ← hz_eq]
      calc x * z * x * z = (x * z * x) * z := by group
        _ = z * z := by rw [h1]
        _ = 1 := hz2
    exact false_of_c4_word hS_symm hS_one hno hxS hzS hxS hzS hc4 hxz1 hzx1
  have horb_ababcac : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x ≠ z → x * y * x * y * z * x * z = 1 → False := by
    intro x y z hx hy hz hxy hyz hxz hrel
    have hxS : x ∈ S := by rcases hx with rfl | rfl | rfl <;> assumption
    have hyS : y ∈ S := by rcases hy with rfl | rfl | rfl <;> assumption
    have hzS : z ∈ S := by rcases hz with rfl | rfl | rfl <;> assumption
    have hx2 : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
    have hy2 : y * y = 1 := by rcases hy with rfl | rfl | rfl <;> assumption
    have hz2 : z * z = 1 := by rcases hz with rfl | rfl | rfl <;> assumption
    have heq : x * y * x * y = z * x * z := by
      have := congrArg (fun t => t * z * x * z) hrel; simpa [mul_assoc, hx2, hz2] using this
    exact case1_no_ab4 hS_symm hS_one hno hxS hyS hzS hx2 hy2 hz2 hxy hyz hxz (by
      calc x * y * x * y * x * y * x * y = (x * y * x * y) * (x * y * x * y) := by group
        _ = (z * x * z) * (z * x * z) := by rw [heq]
        _ = 1 := by simp [mul_assoc, hx2, hz2])
  have horb_abacabc : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x ≠ z → x * y * x * z * x * y * z = 1 → False := by
    intro x y z hx hy hz hxy hyz hxz hrel
    have hxS : x ∈ S := by rcases hx with rfl | rfl | rfl <;> assumption
    have hyS : y ∈ S := by rcases hy with rfl | rfl | rfl <;> assumption
    have hzS : z ∈ S := by rcases hz with rfl | rfl | rfl <;> assumption
    have hx2 : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
    have hy2 : y * y = 1 := by rcases hy with rfl | rfl | rfl <;> assumption
    have hz2 : z * z = 1 := by rcases hz with rfl | rfl | rfl <;> assumption
    have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
    have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy2
    have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
    have hx_comm : x = gcomm z (y * x) := by
      simp only [gcomm, hz_inv, mul_inv_rev, hx_inv, hy_inv]
      have hinv := congrArg Inv.inv hrel
      simp only [mul_inv_rev, hx_inv, hy_inv, hz_inv, mul_assoc] at hinv
      have h1 := congrArg (fun t => t * x) hinv
      simpa [mul_assoc, hx2] using h1.symm
    have hcomm_xyx : x * (y * x * y) = (y * x * y) * x := by
      have hyxy : y * x * y = y * gcomm z (y * x) * y⁻¹ := by rw [← hx_comm, hy_inv]
      rw [hyxy, conj_gcomm, hx_comm]
      exact hM _ _ _ _
    exact case1_no_ab4 hS_symm hS_one hno hxS hyS hzS hx2 hy2 hz2 hxy hyz hxz (by
      calc x * y * x * y * x * y * x * y
          = (x * (y * x * y)) * (x * (y * x * y)) := by group
        _ = ((y * x * y) * x) * (x * (y * x * y)) := by rw [hcomm_xyx]
        _ = y * x * y * (x * x) * y * x * y := by group
        _ = 1 := by simp [mul_assoc, hx2, hy2])
  obtain ⟨d, i, hd1, hd8, hi, hsub⟩ :=
    exists_cyclicSub_of_not_hasPower hS_symm hS_one hno 4 (by omega) ws hws rfl hprod
  simp only [ws, List.length_cons, List.length_nil] at hd8 hi
  interval_cases d
  · exfalso; interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact ha1 hsub | exact hb1 hsub | exact hc1 hsub
  · exfalso; interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      first | exact hab1 hsub | exact hba1 hsub | exact hbc1 hsub | exact hcb1 hsub |
        exact hac1 hsub | exact hca1 hsub
  · exfalso; interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (by simp) (by simp) (by simp) (by simpa [mul_assoc] using hsub)
  · exfalso; interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub <;>
      exact false_of_c4_word hS_symm hS_one hno
        (by assumption) (by assumption) (by assumption) (by assumption)
        (by simpa [mul_assoc] using hsub)
        (by first | exact hab1 | exact hba1 | exact hbc1 | exact hcb1 | exact hac1 | exact hca1)
        (by first | exact hab1 | exact hba1 | exact hbc1 | exact hcb1 | exact hac1 | exact hca1)
  · exfalso; interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    all_goals
      first
      | exact horb_ababc a b c (by simp) (by simp) (by simp) hab hbc hac (by simpa [mul_assoc] using hsub)
      | exact horb_ababc b a c (by simp) (by simp) (by simp) hab.symm hac hbc
          (by first | simpa [mul_assoc] using hsub
                    | (have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this))
      | exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
          (by simp) (by simp) (by simp)
          (by first
              | (have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this)
              | (have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this)
              | (have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this))
      | exact ha1 (by
          have := congrArg (fun t => b * (c * t * c) * b) hsub; simpa [mul_assoc, hb2, hc2] using this)
      | exact hb1 (by
          have := congrArg (fun t => a * (c * t * c) * a) hsub; simpa [mul_assoc, ha2, hc2] using this)
      | exact hc1 (by
          have := congrArg (fun t => b * (a * t * a) * b) hsub; simpa [mul_assoc, ha2, hb2] using this)
      | exact hc1 (by
          have := congrArg (fun t => a * (b * t * b) * a) hsub; simpa [mul_assoc, ha2, hb2] using this)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact (false_of_c4_word hS_symm hS_one hno hb ha hb hc
        (by have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this) hba1 hab1).elim
    · exact (false_of_c4_word hS_symm hS_one hno ha hb hc ha
        (by have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this) hab1 hbc1).elim
    · exact (case1_orb_abcabc hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (by simpa [mul_assoc] using hsub)).elim
    · exact (hab1 (by
        have := congrArg (fun t => c * (b * t * b) * c) hsub; simpa [mul_assoc, hb2, hc2] using this)).elim
    · have := congrArg (fun t => a * c * t * a) hsub
      have h1 : b * c * b = a * c * a := by simpa [mul_assoc, ha2, hc2] using this
      exact h1.symm
    · exact (horb_ababac b a c (by simp) (by simp) (by simp) hab.symm hac hbc (by
        have := congrArg (fun t => b * a * b * t * b * a * b) hsub
        simpa [mul_assoc, ha2, hb2] using this)).elim
    · exact (horb_ababac b a c (by simp) (by simp) (by simp) hab.symm hac hbc (by
        have h1 := congrArg (fun t => c * b * t * b * c) hsub
        simpa [mul_assoc, hb2, hc2] using h1)).elim
    · exact (false_of_c4_word hS_symm hS_one hno hb ha hb ha
        (by have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this) hba1 hab1).elim
    · exact (false_of_c4_word hS_symm hS_one hno ha hb ha hc
        (by have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this) hab1 hba1).elim
    · exact (false_of_c4_word hS_symm hS_one hno hb ha hc hb
        (by have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this) hba1 hac1).elim
    · exact (case1_orb_abcabc hS_symm hS_one hno hb ha hc hb2 ha2 hc2 hab.symm hac hbc
        (by simpa [mul_assoc] using hsub)).elim
    · exact (hba1 (by
        have := congrArg (fun t => c * (a * t * a) * c) hsub; simpa [mul_assoc, ha2, hc2] using this)).elim
    · have := congrArg (fun t => b * c * t * b) hsub
      simpa [mul_assoc, hb2, hc2] using this
    · exact (horb_ababac a b c (by simp) (by simp) (by simp) hab hbc hac (by
        have := congrArg (fun t => a * b * a * t * a * b * a) hsub
        simpa [mul_assoc, ha2, hb2] using this)).elim
    · exact (horb_ababac a b c (by simp) (by simp) (by simp) hab hbc hac (by
        have := congrArg (fun t => c * a * t * a * c) hsub
        simpa [mul_assoc, ha2, hc2] using this)).elim
    · exact (false_of_c4_word hS_symm hS_one hno ha hb ha hb
        (by have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this) hab1 hba1).elim
  · exfalso; interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact horb_abababc a b c (by simp) (by simp) (by simp) hab hbc hac (by
        have := congrArg (fun t => a * b * t * b * a) hsub; simpa [mul_assoc, ha2, hb2] using this)
    · exact horb_abacabc b c a (by simp) (by simp) (by simp) hbc hac.symm hab.symm (by
        have h2 := congrArg (fun t => b * c * t * c * b) hsub
        simpa [mul_assoc, hb2, hc2] using h2)
    · exact horb_abacabc b c a (by simp) (by simp) (by simp) hbc hac.symm hab.symm (by
        have h1 := congrArg (fun t => b * c * b * t * b * c * b) hsub
        simpa [mul_assoc, hb2, hc2] using h1)
    · exact horb_abacabc b c a (by simp) (by simp) (by simp) hbc hac.symm hab.symm (by
        have h1 := congrArg (fun t => b * c * b * a * t * a * b * c * b) hsub
        simpa [mul_assoc, ha2, hb2, hc2] using h1)
    · exact horb_abacabc b c a (by simp) (by simp) (by simp) hbc hac.symm hab.symm (by
        have h2 := congrArg (fun t => a * c * t * c * a) hsub
        simpa [mul_assoc, ha2, hc2] using h2)
    · exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by
          have := congrArg (fun t => b * (a * t * a) * b) hsub; simpa [mul_assoc, ha2, hb2] using this)
    · exact horb_ababcac b a c (by simp) (by simp) (by simp) hab.symm hac hbc (by
        have := congrArg (fun t => c * b * t * b * c) hsub; simpa [mul_assoc, hb2, hc2] using this)
    · exact horb_ababcac b a c (by simp) (by simp) (by simp) hab.symm hac hbc (by
        have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this)
    · exact horb_abababc b a c (by simp) (by simp) (by simp) hab.symm hac hbc (by
        have := congrArg (fun t => b * a * t * a * b) hsub; simpa [mul_assoc, ha2, hb2] using this)
    · exact horb_abacabc a c b (by simp) (by simp) (by simp) hac hbc.symm hab (by
        have := congrArg (fun t => a * c * t * c * a) hsub; simpa [mul_assoc, ha2, hc2] using this)
    · exact horb_abacabc a c b (by simp) (by simp) (by simp) hac hbc.symm hab (by
        have := congrArg (fun t => a * c * a * t * a * c * a) hsub; simpa [mul_assoc, ha2, hc2] using this)
    · exact horb_abacabc a c b (by simp) (by simp) (by simp) hac hbc.symm hab (by
        have h1 := congrArg (fun t => a * c * a * b * t * b * a * c * a) hsub
        simpa [mul_assoc, ha2, hb2, hc2] using h1)
    · exact horb_abacabc a c b (by simp) (by simp) (by simp) hac hbc.symm hab (by
        have := congrArg (fun t => b * c * t * c * b) hsub; simpa [mul_assoc, hb2, hc2] using this)
    · exact case1_no_len3 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by
          have := congrArg (fun t => a * (b * t * b) * a) hsub; simpa [mul_assoc, ha2, hb2] using this)
    · exact horb_ababcac a b c (by simp) (by simp) (by simp) hab hbc hac (by
        have := congrArg (fun t => c * a * t * a * c) hsub; simpa [mul_assoc, ha2, hc2] using this)
    · exact horb_ababcac a b c (by simp) (by simp) (by simp) hab hbc hac (by
        have := congrArg (fun t => c * t * c) hsub; simpa [mul_assoc, hc2] using this)
  · interval_cases i <;>
      simp only [cyclicSub, ws, List.append_cons, List.nil_append, List.drop, List.take,
        List.prod_cons, List.prod_nil, mul_one] at hsub
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [a, b, a, b, c, a, b, c] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim
    · exact (case1_orb_abcabc hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        (by have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this)).elim
    · exact (hab1 (by
        have := congrArg (fun t => c * (b * (a * t * a) * b) * c) hsub
        simpa [mul_assoc, ha2, hb2, hc2] using this)).elim
    · have h1 : c * a * b * c * b * a = 1 := by
        have := congrArg (fun t => b * t * b) hsub; simpa [mul_assoc, hb2] using this
      have h2 := congrArg (fun t => a * c * t * a) h1
      have h3 : b * c * b = a * c * a := by simpa [mul_assoc, ha2, hc2] using h2
      exact h3.symm
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [c, a, b, c, b, a, b, a] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [a, b, c, b, a, b, a, c] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim
    · exact (false_of_c4_word hS_symm hS_one hno hb ha hb ha
        (by have := congrArg (fun t => c * (b * t * b) * c) hsub
            simpa [mul_assoc, hb2, hc2] using this) hba1 hab1).elim
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [c, b, a, b, a, c, b, a] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [b, a, b, a, c, b, a, c] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim
    · exact (case1_orb_abcabc hS_symm hS_one hno hb ha hc hb2 ha2 hc2 hab.symm hac hbc
        (by have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this)).elim
    · exact (hba1 (by
        have := congrArg (fun t => c * (a * (b * t * b) * a) * c) hsub
        simpa [mul_assoc, ha2, hb2, hc2] using this)).elim
    · have h1 : c * b * a * c * a * b = 1 := by
        have := congrArg (fun t => a * t * a) hsub; simpa [mul_assoc, ha2] using this
      have h2 := congrArg (fun t => b * c * t * b) h1
      simpa [mul_assoc, hb2, hc2] using h2
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [c, b, a, c, a, b, a, b] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [b, a, c, a, b, a, b, c] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim
    · exact (false_of_c4_word hS_symm hS_one hno ha hb ha hb
        (by have := congrArg (fun t => c * (a * t * a) * c) hsub
            simpa [mul_assoc, ha2, hc2] using this) hab1 hba1).elim
    · exact (case1_no_len8 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac
        [c, a, b, a, b, c, a, b] (by intro s hs; simp at hs; tauto) rfl (by simpa [mul_assoc] using hsub)
        (by intro k hk; interval_cases k <;> simp <;>
          first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm)).elim

/-- Theorem 3 (Unconditional All-Order Case 1 Closure):
For ANY metabelian group `G` (finite or infinite) and ANY symmetric `S ⊆ G \ {1}` containing
three pairwise-distinct involutions `{a, b, c}`, `CayleyGraph G S` unconditionally satisfies
`HasPower` (contains a simple `C₄`, `C₈`, or `C₁₆`). -/
theorem metabelian_cayley_three_invol_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G) {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  by_contra hno
  have h1 : a * c * a = b * c * b :=
    case1_W1_forces_aca_eq_bcb hS_symm hS_one hM hno ha hb hc ha2 hb2 hc2 hab hbc hac
  have h2 : a * b * a = c * b * c :=
    case1_W1_forces_aca_eq_bcb hS_symm hS_one hM hno ha hc hb ha2 hc2 hb2 hac hbc.symm hab
  have hc_comm_ab : c * (a * b) = (a * b) * c := by
    have hbac : b * a * c = c * b * a := by
      have := congrArg (fun t => b * t * a) h1; simpa [mul_assoc, ha2, hb2] using this.symm
    have hinv := congrArg (fun t => a * b * t * a * b) hbac
    simpa [mul_assoc, ha2, hb2] using hinv.symm
  have hab2_eq : a * b * a * b = c * b * c * b := by
    calc a * b * a * b = (a * b * a) * b := by group
      _ = (c * b * c) * b := by rw [h2]
      _ = c * b * c * b := by group
  have hab2_eq2 : a * b * a * b = b * c * b * c := by
    calc a * b * a * b = c * (a * b) * (a * b) * c := by
          rw [hc_comm_ab, mul_assoc (a * b), hc_comm_ab]; simp [mul_assoc, hc2]
      _ = c * (a * b * a * b) * c := by group
      _ = c * (c * b * c * b) * c := by rw [hab2_eq]
      _ = b * c * b * c := by simp [mul_assoc, hc2]
  have hab4 : a * b * a * b * a * b * a * b = 1 := by
    calc a * b * a * b * a * b * a * b
        = (a * b * a * b) * (a * b * a * b) := by group
      _ = (c * b * c * b) * (b * c * b * c) := by rw [hab2_eq, ← hab2_eq2, hab2_eq2]
      _ = 1 := by simp [mul_assoc, hb2, hc2]
  exact case1_no_ab4 hS_symm hS_one hno ha hb hc ha2 hb2 hc2 hab hbc hac hab4

/-- Theorem 7 (Unified Metabelian Cayley Closure for Case 3 ∪ Case 1):
Any metabelian Cayley graph whose symmetric generating set `S ⊆ G \ {1}` contains either two
distinct non-involution inverse pairs OR three pairwise-distinct involutions unconditionally
satisfies `HasPower` (contains a simple `C₄`, `C₈`, or `C₁₆`). -/
theorem metabelian_cayley_case3_or_case1_hasPower {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (hM : IsMetabelian G)
    (hcase :
      (∃ a b : G, a ∈ S ∧ b ∈ S ∧ a * a ≠ 1 ∧ b * b ≠ 1 ∧ a ≠ b ∧ a ≠ b⁻¹) ∨
      (∃ a b c : G, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a * a = 1 ∧ b * b = 1 ∧ c * c = 1 ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c)) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  rcases hcase with ⟨a, b, ha, hb, ha2, hb2, hab, hab'⟩ | ⟨a, b, c, ha, hb, hc, ha2, hb2, hc2, hab, hbc, hac⟩
  · exact metabelian_cayley_two_noninvol_hasPower hS_symm hS_one hM ha hb ha2 hb2 hab hab'
  · exact metabelian_cayley_three_invol_hasPower hS_symm hS_one hM ha hb hc ha2 hb2 hc2 hab hbc hac

end E64Wave9Agent3
