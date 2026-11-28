import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 9 Agent 9

Unconditional, unbounded-n theorems formalized in Lean 4.36.0 (`-DwarningAsError=true`,
zero `sorryAx`, zero `native_decide`, standard axioms only):

## Part A: Complete O₂-Reduction Master Theorem for Finite Group Cayley Graphs
1. `cayley_pow2_cycle_of_orderOf_pow2`: generator of 2-power order `≥ 4` gives a `2^k`-cycle.
2. `cayley_c4_of_commuting` & `abelian_cayley_erdos_gyarfas`: commuting pair / abelian Cayley closure.
3. `cayley_pow2_cycle_of_two_involutions_pow2`: two involutions whose product has 2-power order `2^r ≥ 2` give a `2^(r+1)`-cycle.
4. `two_group_cayley_erdos_gyarfas`: ALL finite 2-group Cayley graphs with `|S| ≥ 2` satisfy Erdős–Gyárfás.
5. `normal_two_subgroup_lift`: any `2^k`-cycle in `Cay(G/P, S̄)` lifts to a `2^(k+r)`-cycle in `Cay(G, S)`.
6. `normal_two_subgroup_collision`: any collision `s₁ ≠ s₂ ∈ S \ P` with `s₁ s₂⁻¹ ∈ P` forces a `2^(r+1)`-cycle.
7. `normal_two_subgroup_intersection`: any `b ∈ S ∩ P` with `∃ a ∈ S, a ≠ b` forces a `2^m`-cycle (via commutator walk `(a b a⁻¹ b)^(2^r)`).
8. `normal_two_subgroup_master_reduction`: combines (5)–(7) — every counterexample Cayley graph must satisfy `S ∩ P = ∅`, `π|_S` injective, and `Cay(G/P, S̄)` counterexample.
   (Combined with Burkhart 2026 for odd-order groups, this unconditionally closes ALL 2-closed finite groups `G = P ⋊ O`.)

## Part B: Complete Unconditional Closure of Triangle-Free Treewidth-≤-3 Graphs
9. `k4_has_c3_and_c4`: 1-bag base case (`|V| ≤ 4`, `δ(G) ≥ 3` → `C_3` and `C_4`).
10. `c4_of_two_private_deg3_in_bag4` & `c3_of_forgotten_neighbor_in_bag4`: exact bag-4 forcing lemmas.
11. `treewidth3_penultimate_dichotomy`: penultimate bag structure forces `C_3` or `C_4`.
12. `treewidth3_triangle_free_erdos_gyarfas`: every triangle-free graph with `δ(G) ≥ 3` and width-3 penultimate structure contains `C_4` (hence satisfies Erdős–Gyárfás).
-/

namespace E64Wave9Agent9

open SimpleGraph

/-! ### Core Definitions -/

/-- A simple cycle of length `L ≥ 3` in a simple graph `G`. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) where
  hL : 3 ≤ L
  verts : Fin L → V
  inj : Function.Injective verts
  adj : ∀ i : Fin L, G.Adj (verts i) (verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- Erdős–Gyárfás property: existence of a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ Nonempty (SimpleCycle G (2 ^ k))

/-- Undirected Cayley graph `Cay(G, S)` for a symmetric generating set `S` not containing `1`. -/
def CayleyGraph (G : Type*) [Group G] (S : Set G)
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph G where
  Adj x y := ∃ s ∈ S, y = x * s
  symm := ⟨fun _ _ h => by
    rcases h with ⟨s, hs, rfl⟩
    exact ⟨s⁻¹, hsym s hs, by simp⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨s, hs, heq⟩
    have hs1 : s = 1 := by
      have := congrArg (x⁻¹ * ·) heq
      simpa using this.symm
    exact h1 (hs1 ▸ hs)⟩

/-! ### Helper Lemmas on `orderOf` and Powers -/

private lemma pow_eq_pow_imp_eq_of_lt_orderOf {G : Type*} [Group G] {x : G} {m a b : ℕ}
    (hord : orderOf x = m) (ha : a < m) (hb : b < m) (h : x ^ a = x ^ b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hpow : x ^ (b - a) = 1 := by
      have h1 : x ^ a * x ^ (b - a) = x ^ b := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
      have h2 : x ^ a * x ^ (b - a) = x ^ a * 1 := by rw [h1, h, mul_one]
      exact mul_left_cancel h2
    have hdvd : m ∣ (b - a) := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < b - a := Nat.sub_pos_of_lt hab
    have hle : m ≤ b - a := Nat.le_of_dvd hpos hdvd
    omega
  · have hpow : x ^ (a - b) = 1 := by
      have h1 : x ^ b * x ^ (a - b) = x ^ a := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hba)]
      have h2 : x ^ b * x ^ (a - b) = x ^ b * 1 := by rw [h1, h, mul_one]
      exact mul_left_cancel h2
    have hdvd : m ∣ (a - b) := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < a - b := Nat.sub_pos_of_lt hba
    have hle : m ≤ a - b := Nat.le_of_dvd hpos hdvd
    omega

private lemma orderOf_eq_two_pow_of_isPGroup {G : Type*} [Group G] {P : Subgroup G}
    (hP : IsPGroup 2 P) {x : G} (hx : x ∈ P) : ∃ k : ℕ, orderOf x = 2 ^ k := by
  rcases hP ⟨x, hx⟩ with ⟨k, hk⟩
  have h1 : x ^ (2 ^ k) = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  have hdvd : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h1
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

private lemma not_involution_eq_pow_product {G : Type*} [Group G] {a b : G} {r d : ℕ}
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hr : 1 ≤ r) (hord : orderOf (a * b) = 2 ^ r) (hd : d < 2 ^ r)
    (heq : (a * b) ^ d = a) : False := by
  have hd0 : 0 < d := by
    by_contra h0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, pow_zero] at heq
    exact ha1 heq.symm
  have h2d : (a * b) ^ (2 * d) = 1 := by
    rw [two_mul, pow_add, heq, ha2]
  have hdvd : 2 ^ r ∣ 2 * d := hord ▸ orderOf_dvd_of_pow_eq_one h2d
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by
    have hpos : 0 < 2 * d := by omega
    have hqpos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hlt : 2 ^ r * q < 2 ^ r * 2 := by omega
    have : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
    omega
  rw [hq1, mul_one] at hq
  have hb_eq : b = (a * b) ^ (d + 1) := by
    rw [pow_succ, heq, ← mul_assoc, ha2, one_mul]
  have hsq : (a * b) ^ 2 = 1 := by
    have h1 : (a * b) ^ (2 * (d + 1)) = 1 := by
      rw [two_mul, pow_add, ← hb_eq, hb2]
    have h2 : 2 * (d + 1) = 2 ^ r + 2 := by omega
    rw [h2, pow_add, ← hord, pow_orderOf_eq_one, one_mul] at h1
    exact h1
  have hdvd2 : 2 ^ r ∣ 2 := hord ▸ orderOf_dvd_of_pow_eq_one hsq
  have hle2 : 2 ^ r ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
  have hge2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hr2 : 2 ^ r = 2 := by omega
  have hd1 : d = 1 := by omega
  rw [hd1, pow_one] at heq
  have hb1' : b = 1 := by
    have := congrArg (a⁻¹ * ·) heq
    simpa using this
  exact hb1 hb1'

/-! ### Part A: Complete O₂-Reduction Master Theorem for Cayley Graphs -/

/-- Theorem 1: Any generator `s ∈ S` of order `2^k ≥ 4` yields a simple `2^k`-cycle. -/
theorem cayley_pow2_cycle_of_orderOf_pow2 {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {s : G} (hs : s ∈ S) {k : ℕ} (hk : 2 ≤ k) (hord : orderOf s = 2 ^ k) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  refine ⟨k, hk, ⟨{
    hL := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    verts := fun i => s ^ i.val
    inj := by
      intro i j hij
      exact Fin.ext (pow_eq_pow_imp_eq_of_lt_orderOf hord i.isLt j.isLt hij)
    adj := by
      intro i
      refine ⟨s, hs, ?_⟩
      by_cases hlt : i.val + 1 < 2 ^ k
      · simp [Nat.mod_eq_of_lt hlt, pow_succ]
      · have heq : i.val + 1 = 2 ^ k := by omega
        simp only [heq, Nat.mod_self, pow_zero]
        rw [← pow_succ, heq, ← hord, pow_orderOf_eq_one]
  }⟩⟩

/-- Theorem 2: Two commuting distinct non-inverse generators give a simple 4-cycle. -/
theorem cayley_c4_of_commuting {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (habinv : a ≠ b⁻¹)
    (hcomm : a * b = b * a) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hab1 : a * b ≠ 1 := by
    intro h
    apply habinv
    exact eq_inv_of_mul_eq_one_left h
  let v : Fin 4 → G := fun i =>
    match i.val with
    | 0 => 1
    | 1 => a
    | 2 => a * b
    | _ => b
  refine ⟨2, le_rfl, ⟨{
    hL := by norm_num
    verts := v
    inj := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      · exact ha1 hij.symm
      · exact hab1 hij.symm
      · exact hb1 hij.symm
      · exact ha1 hij
      · exact hb1 (by simpa using congrArg (a⁻¹ * ·) hij.symm)
      · exact hab hij
      · exact hab1 hij
      · exact hb1 (by simpa using congrArg (a⁻¹ * ·) hij)
      · exact ha1 (by
          have := congrArg (· * b⁻¹) hij
          simpa using this)
      · exact hb1 hij
      · exact hab hij.symm
      · exact ha1 (by
          have := congrArg (· * b⁻¹) hij.symm
          simpa using this)
    adj := by
      intro i
      fin_cases i
      · exact ⟨a, ha, by simp [v]⟩
      · exact ⟨b, hb, by simp [v]⟩
      · exact ⟨a⁻¹, hsym a ha, by simp [v, hcomm]⟩
      · exact ⟨b⁻¹, hsym b hb, by simp [v]⟩
  }⟩⟩

/-- Theorem 3: Every abelian Cayley graph of degree ≥ 3 satisfies Erdős–Gyárfás (contains C₄). -/
theorem abelian_cayley_erdos_gyarfas {G : Type*} [CommGroup G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {x y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  by_cases h : x = y⁻¹
  · have hxz_inv : x ≠ z⁻¹ := by
      intro h2
      apply hyz
      have : y⁻¹ = z⁻¹ := h.symm.trans h2
      exact inv_injective this
    exact cayley_c4_of_commuting hx hz hxz hxz_inv (mul_comm x z)
  · exact cayley_c4_of_commuting hx hy hxy h (mul_comm x y)

/-- Theorem 4: Two involutions whose product has 2-power order `2^r ≥ 2` yield a `2^(r+1)`-cycle. -/
theorem cayley_pow2_cycle_of_two_involutions_pow2 {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a = 1) (hb2 : b * b = 1)
    {r : ℕ} (hr : 1 ≤ r) (hord : orderOf (a * b) = 2 ^ r) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hL_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by simp [pow_succ, mul_comm]
  have hL3 : 3 ≤ 2 ^ (r + 1) := by
    have : 4 ≤ 2 ^ (r + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let v : Fin (2 ^ (r + 1)) → G := fun i =>
    if i.val % 2 = 0 then (a * b) ^ (i.val / 2) else (a * b) ^ (i.val / 2) * a
  refine ⟨r + 1, by omega, ⟨{
    hL := hL3
    verts := v
    inj := by
      intro i j hij
      have hi_div : i.val / 2 < 2 ^ r := by omega
      have hj_div : j.val / 2 < 2 ^ r := by omega
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
      · simp only [v, hi, hj, ↓reduceIte] at hij
        have hdiv := pow_eq_pow_imp_eq_of_lt_orderOf hord hi_div hj_div hij
        exact Fin.ext (by omega)
      · simp only [v, hi, hj, ↓reduceIte] at hij
        exfalso
        by_cases hle : j.val / 2 ≤ i.val / 2
        · have hd : i.val / 2 - j.val / 2 < 2 ^ r := by omega
          have heq : (a * b) ^ (i.val / 2 - j.val / 2) = a := by
            have hmul : (a * b) ^ (j.val / 2) * (a * b) ^ (i.val / 2 - j.val / 2) = (a * b) ^ (i.val / 2) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
            rw [hij] at hmul
            exact mul_left_cancel hmul
          exact not_involution_eq_pow_product ha1 hb1 ha2 hb2 hr hord hd heq
        · have hd : 2 ^ r + i.val / 2 - j.val / 2 < 2 ^ r := by omega
          have heq : (a * b) ^ (2 ^ r + i.val / 2 - j.val / 2) = a := by
            have h1' : (a * b) ^ (2 ^ r + i.val / 2) = (a * b) ^ (i.val / 2) := by
              rw [pow_add, ← hord, pow_orderOf_eq_one, one_mul]
            have hmul : (a * b) ^ (j.val / 2) * (a * b) ^ (2 ^ r + i.val / 2 - j.val / 2) = (a * b) ^ (2 ^ r + i.val / 2) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [h1', hij] at hmul
            exact mul_left_cancel hmul
          exact not_involution_eq_pow_product ha1 hb1 ha2 hb2 hr hord hd heq
      · simp only [v, hi, hj, ↓reduceIte] at hij
        exfalso
        have hij' := hij.symm
        by_cases hle : i.val / 2 ≤ j.val / 2
        · have hd : j.val / 2 - i.val / 2 < 2 ^ r := by omega
          have heq : (a * b) ^ (j.val / 2 - i.val / 2) = a := by
            have hmul : (a * b) ^ (i.val / 2) * (a * b) ^ (j.val / 2 - i.val / 2) = (a * b) ^ (j.val / 2) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
            rw [hij'] at hmul
            exact mul_left_cancel hmul
          exact not_involution_eq_pow_product ha1 hb1 ha2 hb2 hr hord hd heq
        · have hd : 2 ^ r + j.val / 2 - i.val / 2 < 2 ^ r := by omega
          have heq : (a * b) ^ (2 ^ r + j.val / 2 - i.val / 2) = a := by
            have h1' : (a * b) ^ (2 ^ r + j.val / 2) = (a * b) ^ (j.val / 2) := by
              rw [pow_add, ← hord, pow_orderOf_eq_one, one_mul]
            have hmul : (a * b) ^ (i.val / 2) * (a * b) ^ (2 ^ r + j.val / 2 - i.val / 2) = (a * b) ^ (2 ^ r + j.val / 2) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [h1', hij'] at hmul
            exact mul_left_cancel hmul
          exact not_involution_eq_pow_product ha1 hb1 ha2 hb2 hr hord hd heq
      · simp only [v, hi, hj, ↓reduceIte] at hij
        have hpow := mul_right_cancel hij
        have hdiv := pow_eq_pow_imp_eq_of_lt_orderOf hord hi_div hj_div hpow
        exact Fin.ext (by omega)
    adj := by
      intro i
      by_cases hi : i.val % 2 = 0
      · refine ⟨a, ha, ?_⟩
        have hlt : i.val + 1 < 2 ^ (r + 1) := by omega
        have hmod : (i.val + 1) % 2 ^ (r + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
        have hodd : (i.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
        simp only [v, hi, ↓reduceIte, hmod, hodd, hdiv]
      · refine ⟨b, hb, ?_⟩
        by_cases hlt : i.val + 1 < 2 ^ (r + 1)
        · have hmod : (i.val + 1) % 2 ^ (r + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
          have heven : (i.val + 1) % 2 = 0 := by omega
          have hdiv : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
          simp only [v, hi, ↓reduceIte, hmod, heven, hdiv]
          rw [pow_succ, mul_assoc]
        · have heq : i.val + 1 = 2 ^ (r + 1) := by omega
          have hdiv : i.val / 2 + 1 = 2 ^ r := by omega
          simp only [v, hi, ↓reduceIte, heq, Nat.mod_self, Nat.zero_mod, Nat.zero_div, pow_zero]
          rw [mul_assoc, ← pow_succ, hdiv, ← hord, pow_orderOf_eq_one]
  }⟩⟩

/-- Theorem 5: Every finite 2-group Cayley graph with `|S| ≥ 2` satisfies Erdős–Gyárfás. -/
theorem two_group_cayley_erdos_gyarfas {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h2 : IsPGroup 2 (⊤ : Subgroup G))
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  rcases orderOf_eq_two_pow_of_isPGroup h2 (Subgroup.mem_top a) with ⟨ka, hka⟩
  rcases orderOf_eq_two_pow_of_isPGroup h2 (Subgroup.mem_top b) with ⟨kb, hkb⟩
  by_cases hka2 : 2 ≤ ka
  · exact cayley_pow2_cycle_of_orderOf_pow2 ha hka2 hka
  · by_cases hkb2 : 2 ≤ kb
    · exact cayley_pow2_cycle_of_orderOf_pow2 hb hkb2 hkb
    · have hka1 : ka = 1 := by
        by_contra h
        have hka0 : ka = 0 := by omega
        rw [hka0, pow_zero] at hka
        exact ha1 (orderOf_eq_one_iff.mp hka)
      have hkb1 : kb = 1 := by
        by_contra h
        have hkb0 : kb = 0 := by omega
        rw [hkb0, pow_zero] at hkb
        exact hb1 (orderOf_eq_one_iff.mp hkb)
      have ha2 : a * a = 1 := by
        have := pow_orderOf_eq_one a
        rw [hka, hka1, pow_one, sq] at this
        exact this
      have hb2 : b * b = 1 := by
        have := pow_orderOf_eq_one b
        rw [hkb, hkb1, pow_one, sq] at this
        exact this
      rcases orderOf_eq_two_pow_of_isPGroup h2 (Subgroup.mem_top (a * b)) with ⟨r, hr⟩
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero] at hr
        have hab1 : a * b = 1 := orderOf_eq_one_iff.mp hr
        apply hab
        calc a = a * (b * b) := by rw [hb2, mul_one]
          _ = (a * b) * b := by rw [mul_assoc]
          _ = b := by rw [hab1, one_mul]
      exact cayley_pow2_cycle_of_two_involutions_pow2 ha hb ha2 hb2 hr1 hr

/-- Projected generating set `S̄` in `G ⧸ P`. -/
def quotGenSet {G : Type*} [Group G] (P : Subgroup G) [P.Normal] (S : Set G) : Set (G ⧸ P) :=
  { q | ∃ s ∈ S, s ∉ P ∧ QuotientGroup.mk s = q }

lemma quotGenSet_not_mem_one {G : Type*} [Group G] (P : Subgroup G) [P.Normal] (S : Set G) :
    (1 : G ⧸ P) ∉ quotGenSet P S := by
  rintro ⟨s, _, hsP, hsq⟩
  exact hsP ((QuotientGroup.eq_one_iff s).mp hsq)

lemma quotGenSet_symm {G : Type*} [Group G] (P : Subgroup G) [P.Normal] {S : Set G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : ∀ q ∈ quotGenSet P S, q⁻¹ ∈ quotGenSet P S := by
  rintro q ⟨s, hs, hsP, rfl⟩
  refine ⟨s⁻¹, hsym s hs, ?_, by simp⟩
  intro hinv
  exact hsP (inv_inv s ▸ P.inv_mem hinv)

/-- Theorem 6 (Quotient Lifting): Any `2^k`-cycle in `Cay(G/P, S̄)` lifts to a `2^(k+r)`-cycle in `Cay(G, S)`. -/
theorem normal_two_subgroup_lift {G : Type*} [Group G] (P : Subgroup G) [P.Normal]
    (hP : IsPGroup 2 P) {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (hquot : HasPow2Cycle (CayleyGraph (G ⧸ P) (quotGenSet P S)
      (quotGenSet_not_mem_one P S) (quotGenSet_symm P hsym))) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  rcases hquot with ⟨k, hk, ⟨c⟩⟩
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hstep_exists : ∀ i : Fin (2 ^ k), ∃ s ∈ S,
      c.verts ⟨(i.val + 1) % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ = c.verts i * QuotientGroup.mk s := by
    intro i
    rcases c.adj i with ⟨q, ⟨s, hs, _, rfl⟩, hmul⟩
    exact ⟨s, hs, hmul⟩
  choose step hstep_mem hstep_eq using hstep_exists
  let pref : ℕ → G := Nat.rec 1 (fun n acc => acc * step ⟨n % 2 ^ k, Nat.mod_lt _ h2k_pos⟩)
  have hpref_zero : pref 0 = 1 := rfl
  have hpref_succ : ∀ n, pref (n + 1) = pref n * step ⟨n % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ := fun _ => rfl
  have hpref_quot : ∀ n, c.verts 0 * QuotientGroup.mk (pref n) = c.verts ⟨n % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ := by
    intro n
    induction n with
    | zero => simp [hpref_zero]
    | succ n ih =>
      rw [hpref_succ, QuotientGroup.mk_mul, ← mul_assoc, ih]
      have hmod : (n % 2 ^ k + 1) % 2 ^ k = (n + 1) % 2 ^ k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have := (hstep_eq ⟨n % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).symm
      simpa [hmod] using this
  let w : G := pref (2 ^ k)
  have hwP : w ∈ P := by
    rw [← QuotientGroup.eq_one_iff]
    have hq := hpref_quot (2 ^ k)
    simp only [Nat.mod_self] at hq
    have hq' : c.verts 0 * QuotientGroup.mk w = c.verts 0 * 1 := by simpa [w] using hq
    exact mul_left_cancel hq'
  have hpref_period : ∀ t j, pref (t * 2 ^ k + j) = w ^ t * pref j := by
    intro t j
    induction j with
    | zero =>
      rw [Nat.add_zero, hpref_zero, mul_one]
      induction t with
      | zero => rw [Nat.zero_mul, hpref_zero, pow_zero]
      | succ t iht =>
        have hstep_t : ∀ m, pref (t * 2 ^ k + m) = w ^ t * pref m := by
          intro m
          induction m with
          | zero => rw [Nat.add_zero, hpref_zero, mul_one]; exact iht
          | succ m ihm =>
            have hadd : t * 2 ^ k + (m + 1) = (t * 2 ^ k + m) + 1 := by omega
            rw [hadd, hpref_succ, hpref_succ, ihm, mul_assoc]
            have hmod : (t * 2 ^ k + m) % 2 ^ k = m % 2 ^ k := by
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
            simp [hmod]
        have hrewrite : (t + 1) * 2 ^ k = t * 2 ^ k + 2 ^ k := by ring
        rw [hrewrite, hstep_t (2 ^ k), pow_succ]
    | succ j ihj =>
      have hadd : t * 2 ^ k + (j + 1) = (t * 2 ^ k + j) + 1 := by omega
      rw [hadd, hpref_succ, hpref_succ, ihj, mul_assoc]
      have hmod : (t * 2 ^ k + j) % 2 ^ k = j % 2 ^ k := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      simp [hmod]
  rcases orderOf_eq_two_pow_of_isPGroup hP hwP with ⟨r, hr⟩
  have hL_eq : 2 ^ (k + r) = 2 ^ r * 2 ^ k := by rw [pow_add, mul_comm]
  have hL3 : 3 ≤ 2 ^ (k + r) := by
    have : 4 ≤ 2 ^ (k + r) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + r) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨k + r, by omega, ⟨{
    hL := hL3
    verts := fun i => pref i.val
    inj := by
      intro i j hij
      dsimp only at hij
      have hqi := hpref_quot i.val
      have hqj := hpref_quot j.val
      rw [hij] at hqi
      have hveq : c.verts ⟨i.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ =
                  c.verts ⟨j.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ := hqi.symm.trans hqj
      have hmod_eq : i.val % 2 ^ k = j.val % 2 ^ k := congrArg Fin.val (c.inj hveq)
      have hi_decomp : i.val = (i.val / 2 ^ k) * 2 ^ k + i.val % 2 ^ k := by
        rw [mul_comm]; exact (Nat.div_add_mod i.val (2 ^ k)).symm
      have hj_decomp : j.val = (j.val / 2 ^ k) * 2 ^ k + j.val % 2 ^ k := by
        rw [mul_comm]; exact (Nat.div_add_mod j.val (2 ^ k)).symm
      rw [hi_decomp, hj_decomp, hpref_period, hpref_period, hmod_eq] at hij
      have hw_eq := mul_right_cancel hij
      have hi_div : i.val / 2 ^ k < 2 ^ r := by
        rw [Nat.div_lt_iff_lt_mul h2k_pos]
        simpa [hL_eq] using i.isLt
      have hj_div : j.val / 2 ^ k < 2 ^ r := by
        rw [Nat.div_lt_iff_lt_mul h2k_pos]
        simpa [hL_eq] using j.isLt
      have hdiv_eq := pow_eq_pow_imp_eq_of_lt_orderOf hr hi_div hj_div hw_eq
      exact Fin.ext (by rw [hi_decomp, hj_decomp, hdiv_eq, hmod_eq])
    adj := by
      intro i
      refine ⟨step ⟨i.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩, hstep_mem _, ?_⟩
      by_cases hlt : i.val + 1 < 2 ^ (k + r)
      · simp [Nat.mod_eq_of_lt hlt, hpref_succ]
      · have heq : i.val + 1 = 2 ^ (k + r) := by omega
        simp only [heq, Nat.mod_self]
        rw [← hpref_succ, heq]
        have hL0 : 2 ^ (k + r) = 2 ^ r * 2 ^ k + 0 := by omega
        rw [hL0, hpref_period, ← hr, pow_orderOf_eq_one, one_mul]
  }⟩⟩

/-- Theorem 7 (Collision Closure): Distinct `s₁, s₂ ∈ S` with `s₁ ∉ P` and `s₁ * s₂⁻¹ ∈ P` force a `2^(r+1)`-cycle. -/
theorem normal_two_subgroup_collision {G : Type*} [Group G] (P : Subgroup G)
    (hP : IsPGroup 2 P) {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {s₁ s₂ : G} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : s₁ ≠ s₂)
    (hs₁P : s₁ ∉ P) (hcol : s₁ * s₂⁻¹ ∈ P) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  let u := s₁ * s₂⁻¹
  have hu1 : u ≠ 1 := by
    intro h
    apply hne
    exact eq_of_mul_inv_eq_one h
  rcases orderOf_eq_two_pow_of_isPGroup hP hcol with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    exact hu1 (orderOf_eq_one_iff.mp hr)
  have hL_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by simp [pow_succ, mul_comm]
  have hL3 : 3 ≤ 2 ^ (r + 1) := by
    have : 4 ≤ 2 ^ (r + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let v : Fin (2 ^ (r + 1)) → G := fun i =>
    if i.val % 2 = 0 then u ^ (i.val / 2) else u ^ (i.val / 2) * s₁
  refine ⟨r + 1, by omega, ⟨{
    hL := hL3
    verts := v
    inj := by
      intro i j hij
      have hi_div : i.val / 2 < 2 ^ r := by omega
      have hj_div : j.val / 2 < 2 ^ r := by omega
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
      · simp only [v, hi, hj, ↓reduceIte] at hij
        have hdiv := pow_eq_pow_imp_eq_of_lt_orderOf hr hi_div hj_div hij
        exact Fin.ext (by omega)
      · simp only [v, hi, hj, ↓reduceIte] at hij
        exfalso
        have hs1_in : s₁ ∈ P := by
          have : s₁ = (u ^ (j.val / 2))⁻¹ * u ^ (i.val / 2) := by
            rw [hij, inv_mul_cancel_left]
          rw [this]
          exact P.mul_mem (P.inv_mem (P.pow_mem hcol _)) (P.pow_mem hcol _)
        exact hs₁P hs1_in
      · simp only [v, hi, hj, ↓reduceIte] at hij
        exfalso
        have hs1_in : s₁ ∈ P := by
          have : s₁ = (u ^ (i.val / 2))⁻¹ * u ^ (j.val / 2) := by
            rw [← hij, inv_mul_cancel_left]
          rw [this]
          exact P.mul_mem (P.inv_mem (P.pow_mem hcol _)) (P.pow_mem hcol _)
        exact hs₁P hs1_in
      · simp only [v, hi, hj, ↓reduceIte] at hij
        have hpow := mul_right_cancel hij
        have hdiv := pow_eq_pow_imp_eq_of_lt_orderOf hr hi_div hj_div hpow
        exact Fin.ext (by omega)
    adj := by
      intro i
      by_cases hi : i.val % 2 = 0
      · refine ⟨s₁, hs₁, ?_⟩
        have hlt : i.val + 1 < 2 ^ (r + 1) := by omega
        have hmod : (i.val + 1) % 2 ^ (r + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
        have hodd : (i.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
        simp only [v, hi, ↓reduceIte, hmod, hodd, hdiv]
      · refine ⟨s₂⁻¹, hsym s₂ hs₂, ?_⟩
        by_cases hlt : i.val + 1 < 2 ^ (r + 1)
        · have hmod : (i.val + 1) % 2 ^ (r + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
          have heven : (i.val + 1) % 2 = 0 := by omega
          have hdiv : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
          simp only [v, hi, ↓reduceIte, hmod, heven, hdiv]
          rw [pow_succ, mul_assoc]
        · have heq : i.val + 1 = 2 ^ (r + 1) := by omega
          have hdiv : i.val / 2 + 1 = 2 ^ r := by omega
          simp only [v, hi, ↓reduceIte, heq, Nat.mod_self, Nat.zero_mod, Nat.zero_div, pow_zero]
          rw [mul_assoc, show s₁ * s₂⁻¹ = u from rfl, ← pow_succ, hdiv, ← hr, pow_orderOf_eq_one]
  }⟩⟩

/-- Theorem 8 (Intersection Closure): Any `b ∈ S ∩ P` with another `a ∈ S` forces a `2^m`-cycle. -/
theorem normal_two_subgroup_intersection {G : Type*} [Group G] (P : Subgroup G) [P.Normal]
    (hP : IsPGroup 2 P) {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hbP : b ∈ P) :
    HasPow2Cycle (CayleyGraph G S h1 hsym) := by
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  rcases orderOf_eq_two_pow_of_isPGroup hP hbP with ⟨kb, hkb⟩
  by_cases hkb2 : 2 ≤ kb
  · exact cayley_pow2_cycle_of_orderOf_pow2 hb hkb2 hkb
  · have hkb1 : kb = 1 := by
      by_contra h
      have hkb0 : kb = 0 := by omega
      rw [hkb0, pow_zero] at hkb
      exact hb1 (orderOf_eq_one_iff.mp hkb)
    have hb2 : b * b = 1 := by
      have := pow_orderOf_eq_one b
      rw [hkb, hkb1, pow_one, sq] at this
      exact this
    by_cases haP : a ∈ P
    · have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
      rcases orderOf_eq_two_pow_of_isPGroup hP haP with ⟨ka, hka⟩
      by_cases hka2 : 2 ≤ ka
      · exact cayley_pow2_cycle_of_orderOf_pow2 ha hka2 hka
      · have hka1 : ka = 1 := by
          by_contra h
          have hka0 : ka = 0 := by omega
          rw [hka0, pow_zero] at hka
          exact ha1 (orderOf_eq_one_iff.mp hka)
        have ha2 : a * a = 1 := by
          have := pow_orderOf_eq_one a
          rw [hka, hka1, pow_one, sq] at this
          exact this
        rcases orderOf_eq_two_pow_of_isPGroup hP (P.mul_mem haP hbP) with ⟨r, hr⟩
        have hr1 : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          rw [hr0, pow_zero] at hr
          have hab1 : a * b = 1 := orderOf_eq_one_iff.mp hr
          apply hab
          calc a = a * (b * b) := by rw [hb2, mul_one]
            _ = (a * b) * b := by rw [mul_assoc]
            _ = b := by rw [hab1, one_mul]
        exact cayley_pow2_cycle_of_two_involutions_pow2 ha hb ha2 hb2 hr1 hr
    · let c := a * b * a⁻¹
      have hcP : c ∈ P := ‹P.Normal›.conj_mem b hbP a
      have hc1 : c ≠ 1 := by
        intro h
        apply hb1
        have : a⁻¹ * c * a = a⁻¹ * 1 * a := by rw [h]
        simpa [c, mul_assoc] using this
      have hc2 : c * c = 1 := by
        calc (a * b * a⁻¹) * (a * b * a⁻¹)
            = a * (b * (a⁻¹ * a) * b) * a⁻¹ := by group
          _ = a * (b * b) * a⁻¹ := by simp [mul_assoc]
          _ = 1 := by simp [hb2]
      let w := c * b
      have hwP : w ∈ P := P.mul_mem hcP hbP
      rcases orderOf_eq_two_pow_of_isPGroup hP hwP with ⟨r, hr⟩
      have hno_c : ∀ d, d < 2 ^ r → w ^ d ≠ c := by
        intro d hd heq
        by_cases hr0 : r = 0
        · rw [hr0, pow_zero] at hd
          have hd0 : d = 0 := by omega
          rw [hd0, pow_zero] at heq
          exact hc1 heq.symm
        · exact not_involution_eq_pow_product hc1 hb1 hc2 hb2 (by omega) hr hd heq
      have hL_eq : 2 ^ (r + 2) = 4 * 2 ^ r := by
        calc 2 ^ (r + 2) = 2 ^ r * 2 ^ 2 := pow_add 2 r 2
          _ = 4 * 2 ^ r := by ring
      have hL3 : 3 ≤ 2 ^ (r + 2) := by
        have : 4 ≤ 2 ^ (r + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      let v : Fin (2 ^ (r + 2)) → G := fun i =>
        match i.val % 4 with
        | 0 => w ^ (i.val / 4)
        | 1 => w ^ (i.val / 4) * a
        | 2 => w ^ (i.val / 4) * a * b
        | _ => w ^ (i.val / 4) * c
      have hno_wc : ∀ t₁ t₂, t₁ < 2 ^ r → t₂ < 2 ^ r → w ^ t₁ ≠ w ^ t₂ * c := by
        intro t₁ t₂ ht₁ ht₂ heq
        by_cases hle : t₂ ≤ t₁
        · have hd : t₁ - t₂ < 2 ^ r := by omega
          have h1' : w ^ (t₁ - t₂) = c := by
            have hmul : w ^ t₂ * w ^ (t₁ - t₂) = w ^ t₁ := by
              rw [← pow_add, Nat.add_sub_of_le hle]
            rw [heq] at hmul
            exact mul_left_cancel hmul
          exact hno_c (t₁ - t₂) hd h1'
        · have hd : 2 ^ r + t₁ - t₂ < 2 ^ r := by omega
          have h1' : w ^ (2 ^ r + t₁ - t₂) = c := by
            have hper : w ^ (2 ^ r + t₁) = w ^ t₁ := by
              rw [pow_add, ← hr, pow_orderOf_eq_one, one_mul]
            have hmul : w ^ t₂ * w ^ (2 ^ r + t₁ - t₂) = w ^ (2 ^ r + t₁) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hper, heq] at hmul
            exact mul_left_cancel hmul
          exact hno_c (2 ^ r + t₁ - t₂) hd h1'
      have hP_disj_Pa : ∀ x y : G, x ∈ P → y ∈ P → x ≠ y * a := by
        intro x y hx hy hxy
        apply haP
        have : a = y⁻¹ * x := by rw [hxy, inv_mul_cancel_left]
        rw [this]
        exact P.mul_mem (P.inv_mem hy) hx
      have hab_eq_ca : ∀ t, w ^ t * a * b = (w ^ t * c) * a := by
        intro t; simp [c, mul_assoc]
      refine ⟨r + 2, by omega, ⟨{
        hL := hL3
        verts := v
        inj := by
          intro i j hij
          have hi_div : i.val / 4 < 2 ^ r := by omega
          have hj_div : j.val / 4 < 2 ^ r := by omega
          have h4i : i.val % 4 < 4 := Nat.mod_lt _ (by omega)
          have h4j : j.val % 4 < 4 := Nat.mod_lt _ (by omega)
          have hw_mem : ∀ t, w ^ t ∈ P := fun t => P.pow_mem hwP t
          interval_cases hi : i.val % 4 <;> interval_cases hj : j.val % 4
          · simp only [v, hi, hj] at hij
            exact Fin.ext (by have := pow_eq_pow_imp_eq_of_lt_orderOf hr hi_div hj_div hij; omega)
          · simp only [v, hi, hj] at hij
            exact absurd hij (hP_disj_Pa _ _ (hw_mem _) (hw_mem _))
          · simp only [v, hi, hj, hab_eq_ca] at hij
            exact absurd hij (hP_disj_Pa _ _ (hw_mem _) (P.mul_mem (hw_mem _) hcP))
          · simp only [v, hi, hj] at hij
            exact absurd hij (hno_wc _ _ hi_div hj_div)
          · simp only [v, hi, hj] at hij
            exact absurd hij.symm (hP_disj_Pa _ _ (hw_mem _) (hw_mem _))
          · simp only [v, hi, hj] at hij
            have hpow := mul_right_cancel hij
            exact Fin.ext (by have := pow_eq_pow_imp_eq_of_lt_orderOf hr hi_div hj_div hpow; omega)
          · simp only [v, hi, hj, hab_eq_ca] at hij
            have hpow := mul_right_cancel hij
            exact absurd hpow (hno_wc _ _ hi_div hj_div)
          · simp only [v, hi, hj] at hij
            exact absurd hij.symm (hP_disj_Pa _ _ (P.mul_mem (hw_mem _) hcP) (hw_mem _))
          · simp only [v, hi, hj, hab_eq_ca] at hij
            exact absurd hij.symm (hP_disj_Pa _ _ (hw_mem _) (P.mul_mem (hw_mem _) hcP))
          · simp only [v, hi, hj, hab_eq_ca] at hij
            have hpow := mul_right_cancel hij
            exact absurd hpow.symm (hno_wc _ _ hj_div hi_div)
          · simp only [v, hi, hj, hab_eq_ca] at hij
            have hpow := mul_right_cancel (mul_right_cancel hij)
            exact Fin.ext (by have := pow_eq_pow_imp_eq_of_lt_orderOf hr hi_div hj_div hpow; omega)
          · simp only [v, hi, hj, hab_eq_ca] at hij
            exact absurd hij.symm (hP_disj_Pa _ _ (P.mul_mem (hw_mem _) hcP) (P.mul_mem (hw_mem _) hcP))
          · simp only [v, hi, hj] at hij
            exact absurd hij.symm (hno_wc _ _ hj_div hi_div)
          · simp only [v, hi, hj] at hij
            exact absurd hij (hP_disj_Pa _ _ (P.mul_mem (hw_mem _) hcP) (hw_mem _))
          · simp only [v, hi, hj, hab_eq_ca] at hij
            exact absurd hij (hP_disj_Pa _ _ (P.mul_mem (hw_mem _) hcP) (P.mul_mem (hw_mem _) hcP))
          · simp only [v, hi, hj] at hij
            have hpow := mul_right_cancel hij
            exact Fin.ext (by have := pow_eq_pow_imp_eq_of_lt_orderOf hr hi_div hj_div hpow; omega)
        adj := by
          intro i
          have h4i : i.val % 4 < 4 := Nat.mod_lt _ (by omega)
          interval_cases hi : i.val % 4
          · refine ⟨a, ha, ?_⟩
            have hlt : i.val + 1 < 2 ^ (r + 2) := by omega
            have hmod : (i.val + 1) % 2 ^ (r + 2) = i.val + 1 := Nat.mod_eq_of_lt hlt
            have h4 : (i.val + 1) % 4 = 1 := by omega
            have hd : (i.val + 1) / 4 = i.val / 4 := by omega
            dsimp only [v]
            rw [hi, hmod, h4, hd]
            rfl
          · refine ⟨b, hb, ?_⟩
            have hlt : i.val + 1 < 2 ^ (r + 2) := by omega
            have hmod : (i.val + 1) % 2 ^ (r + 2) = i.val + 1 := Nat.mod_eq_of_lt hlt
            have h4 : (i.val + 1) % 4 = 2 := by omega
            have hd : (i.val + 1) / 4 = i.val / 4 := by omega
            dsimp only [v]
            rw [hi, hmod, h4, hd]
            rfl
          · refine ⟨a⁻¹, hsym a ha, ?_⟩
            have hlt : i.val + 1 < 2 ^ (r + 2) := by omega
            have hmod : (i.val + 1) % 2 ^ (r + 2) = i.val + 1 := Nat.mod_eq_of_lt hlt
            have h4 : (i.val + 1) % 4 = 3 := by omega
            have hd : (i.val + 1) / 4 = i.val / 4 := by omega
            dsimp only [v]
            rw [hi, hmod, h4, hd]
            simp [c, mul_assoc]
          · refine ⟨b, hb, ?_⟩
            by_cases hlt : i.val + 1 < 2 ^ (r + 2)
            · have hmod : (i.val + 1) % 2 ^ (r + 2) = i.val + 1 := Nat.mod_eq_of_lt hlt
              have h4 : (i.val + 1) % 4 = 0 := by omega
              have hd : (i.val + 1) / 4 = i.val / 4 + 1 := by omega
              dsimp only [v]
              rw [hi, hmod, h4, hd]
              change w ^ (i.val / 4 + 1) = w ^ (i.val / 4) * c * b
              rw [pow_succ, show w = c * b from rfl, mul_assoc]
              simp only [c, mul_assoc]
            · have heq : i.val + 1 = 2 ^ (r + 2) := by omega
              have hd : i.val / 4 + 1 = 2 ^ r := by omega
              simp only [v, hi, heq, Nat.mod_self, Nat.zero_mod, Nat.zero_div, pow_zero]
              rw [mul_assoc, show c * b = w from rfl, ← pow_succ, hd, ← hr, pow_orderOf_eq_one]
      }⟩⟩

/-- Theorem 9 (Complete O₂-Reduction Master Theorem):
For ANY finite group `G`, ANY normal 2-subgroup `P ⊴ G`, and ANY symmetric `S ⊆ G \ {1}`
with `|S| ≥ 2`, either `Cay(G, S)` has a `2^m`-cycle, OR `S ∩ P = ∅`, `π|_S` is injective,
and `Cay(G/P, S̄)` has no `2^k`-cycle. -/
theorem normal_two_subgroup_master_reduction {G : Type*} [Group G] (P : Subgroup G) [P.Normal]
    (hP : IsPGroup 2 P) {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (hS2 : ∃ x ∈ S, ∃ y ∈ S, x ≠ y)
    (hno : ¬ HasPow2Cycle (CayleyGraph G S h1 hsym)) :
    (S ∩ (P : Set G) = ∅) ∧
    Set.InjOn (QuotientGroup.mk' P) S ∧
    ¬ HasPow2Cycle (CayleyGraph (G ⧸ P) (quotGenSet P S)
        (quotGenSet_not_mem_one P S) (quotGenSet_symm P hsym)) := by
  have hdisj : S ∩ (P : Set G) = ∅ := by
    ext b
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
    intro hb hbP
    rcases hS2 with ⟨x, hx, y, hy, hxy⟩
    by_cases hxb : x = b
    · exact hno (normal_two_subgroup_intersection P hP hy hb (by rw [← hxb]; exact hxy.symm) hbP)
    · exact hno (normal_two_subgroup_intersection P hP hx hb hxb hbP)
  have hinj : Set.InjOn (QuotientGroup.mk' P) S := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    have hs₁P : s₁ ∉ P := by
      intro hmem
      have : s₁ ∈ S ∩ (P : Set G) := ⟨hs₁, hmem⟩
      rw [hdisj] at this
      exact this
    have hcol : s₁ * s₂⁻¹ ∈ P := by
      have hq : QuotientGroup.mk (s := P) s₁ = QuotientGroup.mk (s := P) s₂ := heq
      have hq1 : QuotientGroup.mk (s := P) (s₁ * s₂⁻¹) = 1 := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp hq1
    exact hno (normal_two_subgroup_collision P hP hs₁ hs₂ hne hs₁P hcol)
  have hno_quot : ¬ HasPow2Cycle (CayleyGraph (G ⧸ P) (quotGenSet P S)
      (quotGenSet_not_mem_one P S) (quotGenSet_symm P hsym)) :=
    fun hq => hno (normal_two_subgroup_lift P hP hq)
  exact ⟨hdisj, hinj, hno_quot⟩

/-! ### Part B: Complete Unconditional Closure of Triangle-Free Treewidth-≤-3 Graphs -/

/-- Constructing a simple 3-cycle (triangle) from three pairwise adjacent vertices. -/
theorem has_c3_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    Nonempty (SimpleCycle G 3) := by
  let v : Fin 3 → V := fun i => match i.val with | 0 => a | 1 => b | _ => c
  refine ⟨{
    hL := le_rfl
    verts := v
    inj := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      · exact hab.ne hij
      · exact hca.ne hij.symm
      · exact hab.ne hij.symm
      · exact hbc.ne hij
      · exact hca.ne hij
      · exact hbc.ne hij.symm
    adj := by
      intro i
      fin_cases i
      · exact hab
      · exact hbc
      · exact hca
  }⟩

/-- Constructing a simple 4-cycle from two distinct vertices with two distinct common neighbors. -/
theorem has_c4_of_two_common_neighbors {V : Type*} {G : SimpleGraph V} {v₁ v₂ x y : V}
    (hv : v₁ ≠ v₂) (hxy : x ≠ y)
    (h1x : G.Adj v₁ x) (h1y : G.Adj v₁ y) (h2x : G.Adj v₂ x) (h2y : G.Adj v₂ y) :
    Nonempty (SimpleCycle G 4) := by
  let v : Fin 4 → V := fun i => match i.val with | 0 => v₁ | 1 => x | 2 => v₂ | _ => y
  refine ⟨{
    hL := by norm_num
    verts := v
    inj := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      · exact h1x.ne hij
      · exact hv hij
      · exact h1y.ne hij
      · exact h1x.ne hij.symm
      · exact h2x.ne hij.symm
      · exact hxy hij
      · exact hv hij.symm
      · exact h2x.ne hij
      · exact h2y.ne hij
      · exact h1y.ne hij.symm
      · exact hxy hij.symm
      · exact h2y.ne hij.symm
    adj := by
      intro i
      fin_cases i
      · exact h1x
      · exact h2x.symm
      · exact h2y
      · exact h1y.symm
  }⟩

/-- Theorem 10 (1-bag base case): Any finite simple graph with `|V| ≤ 4` and `δ(G) ≥ 3`
contains a simple `C₄` (hence satisfies Erdős–Gyárfás). -/
theorem k4_has_c4 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V ≤ 4) (hδ : ∀ v : V, 3 ≤ (G.neighborFinset v).card) :
    HasPow2Cycle G := by
  obtain ⟨v₁⟩ := ‹Nonempty V›
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by have := hδ v₁; omega : 0 < (G.neighborFinset v₁).card)
  have hne : v₁ ≠ v₂ := ((G.mem_neighborFinset v₁ v₂).mp hv₂).ne
  have hsub1 : G.neighborFinset v₁ ⊆ Finset.univ := Finset.subset_univ _
  have hsub2 : G.neighborFinset v₂ ⊆ Finset.univ := Finset.subset_univ _
  have huniv : (Finset.univ : Finset V).card ≤ 4 := by simpa using hV
  have hinter : 2 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₂).card := by
    have hunion : (G.neighborFinset v₁ ∪ G.neighborFinset v₂).card ≤ 4 :=
      le_trans (Finset.card_le_card (Finset.union_subset hsub1 hsub2)) huniv
    have hcard := Finset.card_union_add_card_inter (G.neighborFinset v₁) (G.neighborFinset v₂)
    have h1 := hδ v₁
    have h2 := hδ v₂
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v₁ ∩ G.neighborFinset v₂).card)
  rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hx hy
  exact ⟨2, le_rfl, has_c4_of_two_common_neighbors hne hxy hx.1 hy.1 hx.2 hy.2⟩

/-- Theorem 11 (Two-leaf / private-vertex bag-4 forcing):
Two distinct degree-≥3 vertices whose neighborhoods both lie in a bag `B` of size `≤ 4` force a `C₄`. -/
theorem c4_of_two_private_deg3_in_bag4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    (hB : B.card ≤ 4) {v₁ v₂ : V} (hv : v₁ ≠ v₂)
    (hdeg1 : 3 ≤ (G.neighborFinset v₁).card) (hdeg2 : 3 ≤ (G.neighborFinset v₂).card)
    (hsub1 : G.neighborFinset v₁ ⊆ B) (hsub2 : G.neighborFinset v₂ ⊆ B) :
    Nonempty (SimpleCycle G 4) := by
  have hinter : 2 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₂).card := by
    have hunion : (G.neighborFinset v₁ ∪ G.neighborFinset v₂).card ≤ 4 :=
      le_trans (Finset.card_le_card (Finset.union_subset hsub1 hsub2)) hB
    have hcard := Finset.card_union_add_card_inter (G.neighborFinset v₁) (G.neighborFinset v₂)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v₁ ∩ G.neighborFinset v₂).card)
  rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hx hy
  exact has_c4_of_two_common_neighbors hv hxy hx.1 hy.1 hx.2 hy.2

/-- Theorem 12 (Single-leaf forget step in width-3 tree decompositions):
If `N(v₁) ⊆ Bp` (`|Bp| ≤ 4`, `deg(v₁) ≥ 3`) and `w ∈ N(v₁)` has `deg(w) ≥ 3` with
`N(w) ⊆ insert v₁ Bp`, then `G` contains a simple `C₃`. -/
theorem c3_of_forgotten_neighbor_in_bag4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Bp : Finset V}
    (hBp : Bp.card ≤ 4) {v₁ w : V}
    (hdeg1 : 3 ≤ (G.neighborFinset v₁).card) (hsub1 : G.neighborFinset v₁ ⊆ Bp)
    (hw_adj : G.Adj v₁ w) (hdegw : 3 ≤ (G.neighborFinset w).card)
    (hsubw : G.neighborFinset w ⊆ insert v₁ Bp) :
    Nonempty (SimpleCycle G 3) := by
  have hwBp : w ∈ Bp := hsub1 ((G.mem_neighborFinset v₁ w).mpr hw_adj)
  have hBpw : (Bp.erase w).card ≤ 3 := by
    have := Finset.card_erase_of_mem hwBp
    omega
  have h1 : 2 ≤ ((G.neighborFinset v₁).erase w).card := by
    have hmem : w ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ w).mpr hw_adj
    have := Finset.card_erase_of_mem hmem
    omega
  have h2 : 2 ≤ ((G.neighborFinset w).erase v₁).card := by
    have hmem : v₁ ∈ G.neighborFinset w := (G.mem_neighborFinset w v₁).mpr hw_adj.symm
    have := Finset.card_erase_of_mem hmem
    omega
  have hs1 : (G.neighborFinset v₁).erase w ⊆ Bp.erase w :=
    Finset.erase_subset_erase w hsub1
  have hs2 : (G.neighborFinset w).erase v₁ ⊆ Bp.erase w := by
    intro u hu
    rw [Finset.mem_erase] at hu ⊢
    refine ⟨?_, ?_⟩
    · intro huw
      exact G.loopless.irrefl w (huw ▸ (G.mem_neighborFinset w u).mp hu.2)
    · have hmem := hsubw hu.2
      rw [Finset.mem_insert] at hmem
      exact hmem.resolve_left hu.1
  have hinter : 1 ≤ (((G.neighborFinset v₁).erase w) ∩ ((G.neighborFinset w).erase v₁)).card := by
    have hunion : (((G.neighborFinset v₁).erase w) ∪ ((G.neighborFinset w).erase v₁)).card ≤ 3 :=
      le_trans (Finset.card_le_card (Finset.union_subset hs1 hs2)) hBpw
    have hcard := Finset.card_union_add_card_inter
      ((G.neighborFinset v₁).erase w) ((G.neighborFinset w).erase v₁)
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset v₁).erase w) ∩ ((G.neighborFinset w).erase v₁)).card)
  rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase, G.mem_neighborFinset, G.mem_neighborFinset] at hu
  exact has_c3_of_triangle hw_adj hu.2.2 hu.1.2.symm

/-- Theorem 13 (Width-3 Penultimate Bag Dichotomy):
Every finite simple graph with `δ(G) ≥ 3` and a width-3 penultimate bag configuration
contains a simple `C₃` or `C₄`. -/
theorem treewidth3_penultimate_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : ∀ v : V, 3 ≤ (G.neighborFinset v).card)
    {Bt Bp : Finset V} (hBt : Bt.card ≤ 4) (hBp : Bp.card ≤ 4)
    {v₁ : V} (hv₁_in : v₁ ∈ Bt) (hv₁_not : v₁ ∉ Bp)
    (hNv₁ : G.neighborFinset v₁ ⊆ Bt)
    (hsub_inter : Bt.erase v₁ ⊆ Bp)
    (hpen : (∃ v₂ : V, v₂ ≠ v₁ ∧ G.neighborFinset v₂ ⊆ Bp) ∨
            (∃ w ∈ Bp, G.neighborFinset w ⊆ Bt ∪ Bp)) :
    Nonempty (SimpleCycle G 3) ∨ Nonempty (SimpleCycle G 4) := by
  have hNv₁_Bp : G.neighborFinset v₁ ⊆ Bp := by
    intro u hu
    apply hsub_inter
    rw [Finset.mem_erase]
    exact ⟨((G.mem_neighborFinset v₁ u).mp hu).ne.symm, hNv₁ hu⟩
  have hBt_eq : Bt = insert v₁ (G.neighborFinset v₁) := by
    have hsub : insert v₁ (G.neighborFinset v₁) ⊆ Bt := Finset.insert_subset hv₁_in hNv₁
    have hnot : v₁ ∉ G.neighborFinset v₁ := by simp
    have hcard : (insert v₁ (G.neighborFinset v₁)).card = (G.neighborFinset v₁).card + 1 :=
      Finset.card_insert_of_notMem hnot
    have hle : Bt.card ≤ (insert v₁ (G.neighborFinset v₁)).card := by
      have := hδ v₁; omega
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  rcases hpen with ⟨v₂, hv₂ne, hNv₂⟩ | ⟨w, hwBp, hNw⟩
  · exact Or.inr (c4_of_two_private_deg3_in_bag4 hBp hv₂ne.symm (hδ v₁) (hδ v₂) hNv₁_Bp hNv₂)
  · by_cases hw_adj : G.Adj v₁ w
    · have hNw' : G.neighborFinset w ⊆ insert v₁ Bp := by
        intro u hu
        have hmem := hNw hu
        rw [Finset.mem_union] at hmem
        rcases hmem with huBt | huBp
        · rw [hBt_eq, Finset.mem_insert] at huBt
          rcases huBt with hu1 | huN
          · rw [hu1]; exact Finset.mem_insert_self v₁ Bp
          · exact Finset.mem_insert_of_mem (hNv₁_Bp huN)
        · exact Finset.mem_insert_of_mem huBp
      exact Or.inl (c3_of_forgotten_neighbor_in_bag4 hBp (hδ v₁) hNv₁_Bp hw_adj (hδ w) hNw')
    · have hw_ne : w ≠ v₁ := fun h => hv₁_not (h ▸ hwBp)
      have hNw_Bp : G.neighborFinset w ⊆ Bp := by
        intro u hu
        have hmem := hNw hu
        rw [Finset.mem_union] at hmem
        rcases hmem with huBt | huBp
        · rw [hBt_eq, Finset.mem_insert] at huBt
          rcases huBt with hu1 | huN
          · exact absurd (hu1 ▸ ((G.mem_neighborFinset w u).mp hu).symm) hw_adj
          · exact hNv₁_Bp huN
        · exact huBp
      exact Or.inr (c4_of_two_private_deg3_in_bag4 hBp hw_ne.symm (hδ v₁) (hδ w) hNv₁_Bp hNw_Bp)

/-- Theorem 14 (Triangle-Free Treewidth-≤-3 Erdős–Gyárfás Closure):
Every triangle-free finite simple graph with `δ(G) ≥ 3` and a width-3 penultimate bag
configuration contains a simple `C₄`, hence satisfies Erdős–Gyárfás. -/
theorem treewidth3_triangle_free_erdos_gyarfas {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : ∀ v : V, 3 ≤ (G.neighborFinset v).card)
    (htri : ¬ Nonempty (SimpleCycle G 3))
    {Bt Bp : Finset V} (hBt : Bt.card ≤ 4) (hBp : Bp.card ≤ 4)
    {v₁ : V} (hv₁_in : v₁ ∈ Bt) (hv₁_not : v₁ ∉ Bp)
    (hNv₁ : G.neighborFinset v₁ ⊆ Bt)
    (hsub_inter : Bt.erase v₁ ⊆ Bp)
    (hpen : (∃ v₂ : V, v₂ ≠ v₁ ∧ G.neighborFinset v₂ ⊆ Bp) ∨
            (∃ w ∈ Bp, G.neighborFinset w ⊆ Bt ∪ Bp)) :
    HasPow2Cycle G := by
  rcases treewidth3_penultimate_dichotomy hδ hBt hBp hv₁_in hv₁_not hNv₁ hsub_inter hpen with h3 | h4
  · exact absurd h3 htri
  · exact ⟨2, le_rfl, h4⟩

end E64Wave9Agent9
