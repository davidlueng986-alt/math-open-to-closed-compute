import Mathlib

/-!
# Wave 9 Agent 5 — Unconditional Unbounded-n Closure Theorems for Erdős Problem #64

This module proves four unconditional, unbounded-order theorem families for the
Erdős–Gyárfás Conjecture (Erdős Problem #64: every finite simple graph with δ(G) ≥ 3
contains a simple cycle of length 2^k for some k ≥ 2), directly advancing the post-Nov 2026
even-order and cubic Cayley frontier:

1. **Complete Unconditional Closure of All Abelian Bi-Cayley & Generalized Dihedral Cubic Graphs**
   (`biCayley_abelian_has_4_8_16`, `biCayley_abelian_erdos_gyarfas`):
   For ANY abelian group `A` (finite or infinite) and ANY three distinct elements `a₀, a₁, a₂ ∈ A`,
   the 3-regular bipartite graph `BiCay(A; {a₀, a₁, a₂})` contains a simple cycle of length 4, 8, or 16.
2. **Unconditional Normal 2-Subgroup Lifting (All Groups, Including Cubic & Non-Solvable)**
   (`normal_two_subgroup_lift_pow2_cycle`, `normal_finite_two_group_lift_pow2_cycle`):
   If `P ◁ G` is a normal 2-subgroup and `Cay(G/P, S̄)` has a simple `2^k`-cycle (`k ≥ 2`), then
   `Cay(G, S)` has a simple `2^(k+r)`-cycle for some `r ≥ 0`.
3. **Unconditional General Abelian Figure-Eight Lifting (Even & Odd Order)**
   (`abelian_figure_eight_lift_pow2_cycle`):
   If `A ◁ G` is any normal abelian subgroup and two simple `2^k`-cycles in `G/A` intersect only at `1`,
   then `Cay(G, S)` contains a simple cycle of length `2^k`, `2^(k+1)`, or `2^(k+2)`.
4. **Universal Metabelian Commutator Cycles & Type I Cubic Metabelian Girth ≥ 7 Closure**:
   - `metabelian_type1_wI_eq_one`: `w_I(a,b,c) = [(ab)^2, cabc] = 1` (length 16) in every metabelian group.
   - `metabelian_type1_girth7_has_pow2_cycle`: Every Type I cubic metabelian Cayley graph with
     `G/G' ≅ (ℤ/2ℤ)^3` and girth ≥ 7 contains a simple cycle of length 8 or 16.
   - `non_metabelian_abc2_universal_16_walk`: In ANY group (even non-solvable!) with
     `a^2 = b^2 = c^2 = (abc)^2 = 1`, the length-16 word `abababcacababcbc = 1`.
   - `metabelian_deg4_w4_eq_one` (length 16) and `metabelian_type2_wII_eq_one` (length 32).
-/

namespace E64Wave9Agent5

/-! ## Section 1: Graph Foundations, Simple Cycles, Cayley & Bi-Cayley Graphs -/

/-- A simple cycle of length `n ≥ 3` in a simple graph `G` is an injective cyclic sequence
of `n` vertices where consecutive vertices (modulo `n`) are adjacent. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ f : Fin n → V, Function.Injective f ∧
    ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

/-- A graph satisfies the Erdős–Gyárfás conclusion if it contains a simple cycle of length `2^k`
for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycle G (2 ^ k)

/-- The undirected Cayley graph `Cay(G, S)` for a symmetric, identity-free subset `S ⊆ G`. -/
def cayleyGraph (G : Type*) [Group G] (S : Set G)
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hOne : (1 : G) ∉ S) : SimpleGraph G where
  Adj x y := x⁻¹ * y ∈ S
  symm x y h := by
    have h' := hSymm (x⁻¹ * y) h
    simpa [mul_inv_rev] using h'
  loopless x h := by
    simpa using hOne (by simpa using h)

/-- Prefix product of the first `i` elements of a list `w : List G`. -/
def prefixProd {G : Type*} [Group G] (w : List G) (i : ℕ) : G :=
  (w.take i).prod

lemma prefixProd_zero {G : Type*} [Group G] (w : List G) : prefixProd w 0 = 1 := by
  simp [prefixProd]

lemma prefixProd_succ {G : Type*} [Group G] (w : List G) (i : ℕ) (hi : i < w.length) :
    prefixProd w (i + 1) = prefixProd w i * w[i] := by
  simp [prefixProd, List.take_succ_eq_append_getElem hi]

lemma prefixProd_length {G : Type*} [Group G] (w : List G) :
    prefixProd w w.length = w.prod := by
  simp [prefixProd]

/-- A word `w : List G` of length `n ≥ 3` with letters in `S`, total product `1`, and pairwise
distinct prefix products yields a simple `n`-cycle in `cayleyGraph G S`. -/
theorem cayleyGraph_hasSimpleCycle_of_word {G : Type*} [Group G] {S : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hOne : (1 : G) ∉ S)
    (w : List G) (hlen : 3 ≤ w.length)
    (hmem : ∀ g ∈ w, g ∈ S) (hprod : w.prod = 1)
    (hinj : Function.Injective (fun i : Fin w.length => prefixProd w i.val)) :
    HasSimpleCycle (cayleyGraph G S hSymm hOne) w.length := by
  refine ⟨hlen, fun i => prefixProd w i.val, hinj, ?_⟩
  intro i
  change (prefixProd w i.val)⁻¹ * prefixProd w ((i.val + 1) % w.length) ∈ S
  by_cases hlast : i.val + 1 < w.length
  · rw [Nat.mod_eq_of_lt hlast, prefixProd_succ w i.val i.isLt]
    rw [inv_mul_cancel_left]
    exact hmem _ (List.getElem_mem i.isLt)
  · have heq : i.val + 1 = w.length := by omega
    rw [heq, Nat.mod_self, prefixProd_zero]
    have hstep := prefixProd_succ w i.val i.isLt
    rw [heq, prefixProd_length, hprod] at hstep
    have hinv : (prefixProd w i.val)⁻¹ * 1 = w[i.val] := by
      calc (prefixProd w i.val)⁻¹ * 1
          = (prefixProd w i.val)⁻¹ * (prefixProd w i.val * w[i.val]) := by rw [← hstep]
        _ = w[i.val] := inv_mul_cancel_left _ _
    rw [hinv]
    exact hmem _ (List.getElem_mem i.isLt)

/-- The 3-regular bipartite bi-Cayley graph `BiCay(A; {a₀, a₁, a₂})` over an abelian group `A`. -/
def biCayleyGraph (A : Type*) [AddCommGroup A] (a₀ a₁ a₂ : A) : SimpleGraph (Bool × A) where
  Adj u v :=
    match u.1, v.1 with
    | false, true => v.2 = u.2 + a₀ ∨ v.2 = u.2 + a₁ ∨ v.2 = u.2 + a₂
    | true, false => u.2 = v.2 + a₀ ∨ u.2 = v.2 + a₁ ∨ u.2 = v.2 + a₂
    | _, _ => False
  symm u v h := by
    cases hu : u.1 <;> cases hv : v.1 <;> simp [hu, hv] at h ⊢
    · exact h
    · exact h
  loopless u h := by
    cases hu : u.1 <;> simp [hu] at h

/-- Shifting all three generators of `biCayleyGraph` by `-a₀` preserves simple cycles. -/
theorem biCayleyGraph_shift_cycle {A : Type*} [AddCommGroup A] (a₀ a₁ a₂ : A) (n : ℕ)
    (h : HasSimpleCycle (biCayleyGraph A 0 (a₁ - a₀) (a₂ - a₀)) n) :
    HasSimpleCycle (biCayleyGraph A a₀ a₁ a₂) n := by
  rcases h with ⟨hn, f, hinj, hadj⟩
  let φ : Bool × A → Bool × A := fun p => if p.1 then (true, p.2 + a₀) else (false, p.2)
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    cases hp : p.1 <;> cases hq : q.1 <;> simp [φ, hp, hq] at hpq
    · exact Prod.ext (hp.trans hq.symm) hpq
    · exact Prod.ext (hp.trans hq.symm) hpq
  refine ⟨hn, φ ∘ f, hφ_inj.comp hinj, ?_⟩
  intro i
  have hi := hadj i
  dsimp only [Function.comp_apply, biCayleyGraph] at hi ⊢
  cases h1 : (f i).1 <;> cases h2 : (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 <;>
    simp [φ, h1, h2] at hi ⊢
  · rcases hi with h0 | h0 | h0
    · left; rw [h0]; abel
    · right; left; rw [h0]; abel
    · right; right; rw [h0]; abel
  · rcases hi with h0 | h0 | h0
    · left; rw [h0]; abel
    · right; left; rw [h0]; abel
    · right; right; rw [h0]; abel

/-! ## Section 2: Complete Unconditional Closure of All Abelian Bi-Cayley Cubic Graphs -/

section BiCayleyClosure

variable {A : Type*} [AddCommGroup A]

/-- Coordinate-based cycle builder for `biCayleyGraph A 0 u v`. -/
theorem biCayley_cycle_of_coords {u v : A} {n : ℕ} (hn : 3 ≤ n)
    (coords : Fin n → Bool × ℤ × ℤ)
    (hadj_z : ∀ i : Fin n,
      let p := coords i
      let q := coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      (p.1 = false ∧ q.1 = true ∧
        ((q.2.1 - p.2.1 = 0 ∧ q.2.2 - p.2.2 = 0) ∨
         (q.2.1 - p.2.1 = 1 ∧ q.2.2 - p.2.2 = 0) ∨
         (q.2.1 - p.2.1 = 0 ∧ q.2.2 - p.2.2 = 1))) ∨
      (p.1 = true ∧ q.1 = false ∧
        ((p.2.1 - q.2.1 = 0 ∧ p.2.2 - q.2.2 = 0) ∨
         (p.2.1 - q.2.1 = 1 ∧ p.2.2 - q.2.2 = 0) ∨
         (p.2.1 - q.2.1 = 0 ∧ p.2.2 - q.2.2 = 1))))
    (hdiff : ∀ i j : Fin n, i ≠ j → (coords i).1 = (coords j).1 →
      ((coords i).2.1 - (coords j).2.1) • u + ((coords i).2.2 - (coords j).2.2) • v ≠ 0) :
    HasSimpleCycle (biCayleyGraph A 0 u v) n := by
  let f : Fin n → Bool × A := fun i => ((coords i).1, (coords i).2.1 • u + (coords i).2.2 • v)
  refine ⟨hn, f, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hside : (coords i).1 = (coords j).1 := congrArg Prod.fst hij
    have hval : (coords i).2.1 • u + (coords i).2.2 • v =
        (coords j).2.1 • u + (coords j).2.2 • v := congrArg Prod.snd hij
    have hsub : ((coords i).2.1 - (coords j).2.1) • u + ((coords i).2.2 - (coords j).2.2) • v = 0 := by
      rw [sub_zsmul, sub_zsmul]
      have : ((coords i).2.1 • u + (coords i).2.2 • v) -
          ((coords j).2.1 • u + (coords j).2.2 • v) = 0 := sub_eq_zero.mpr hval
      calc (coords i).2.1 • u - (coords j).2.1 • u + ((coords i).2.2 • v - (coords j).2.2 • v)
          = ((coords i).2.1 • u + (coords i).2.2 • v) -
            ((coords j).2.1 • u + (coords j).2.2 • v) := by abel
        _ = 0 := this
    exact hdiff i j hne hside hsub
  · intro i
    have h := hadj_z i
    dsimp only [f, biCayleyGraph]
    rcases h with ⟨hp, hq, hstep⟩ | ⟨hp, hq, hstep⟩
    · simp only [hp, hq]
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have e1 : (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.1 = (coords i).2.1 := by omega
        have e2 : (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.2 = (coords i).2.2 := by omega
        rw [e1, e2, add_zero]
      · right; left
        have e1 : (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.1 = (coords i).2.1 + 1 := by omega
        have e2 : (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.2 = (coords i).2.2 := by omega
        rw [e1, e2, add_zsmul, one_zsmul]; abel
      · right; right
        have e1 : (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.1 = (coords i).2.1 := by omega
        have e2 : (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.2 = (coords i).2.2 + 1 := by omega
        rw [e1, e2, add_zsmul, one_zsmul]; abel
    · simp only [hp, hq]
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have e1 : (coords i).2.1 = (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.1 := by omega
        have e2 : (coords i).2.2 = (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.2 := by omega
        rw [e1, e2, add_zero]
      · right; left
        have e1 : (coords i).2.1 = (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.1 + 1 := by omega
        have e2 : (coords i).2.2 = (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.2 := by omega
        rw [e1, e2, add_zsmul, one_zsmul]; abel
      · right; right
        have e1 : (coords i).2.1 = (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.1 := by omega
        have e2 : (coords i).2.2 = (coords ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).2.2 + 1 := by omega
        rw [e1, e2, add_zsmul, one_zsmul]; abel

/-- 4-cycle when `2 • u = 0` (`u ≠ 0`). -/
theorem biCayley_c4_of_two_u {u v : A} (hu : u ≠ 0) (h2u : (2 : ℤ) • u = 0) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 4 := by
  have hneg : -u = u := by
    have : -u = -u + (2 : ℤ) • u := by rw [h2u, add_zero]
    rw [two_zsmul] at this; simpa [add_assoc] using this
  let f : Fin 4 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, 0)
    | ⟨2, _⟩ => (false, -u)
    | ⟨3, _⟩ => (true, -u)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  · intro i
    fin_cases i <;> simp [f, biCayleyGraph]
    · right; left; abel
    · right; left; rw [hneg]

/-- 4-cycle when `2 • v = 0` (`v ≠ 0`). -/
theorem biCayley_c4_of_two_v {u v : A} (hv : v ≠ 0) (h2v : (2 : ℤ) • v = 0) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 4 := by
  have hneg : -v = v := by
    have : -v = -v + (2 : ℤ) • v := by rw [h2v, add_zero]
    rw [two_zsmul] at this; simpa [add_assoc] using this
  let f : Fin 4 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, 0)
    | ⟨2, _⟩ => (false, -v)
    | ⟨3, _⟩ => (true, -v)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  · intro i
    fin_cases i <;> simp [f, biCayleyGraph]
    · right; right; abel
    · right; right; rw [hneg]

/-- 4-cycle when `2 • (v - u) = 0` (`u ≠ v`). -/
theorem biCayley_c4_of_two_vu {u v : A} (huv : u ≠ v) (h2 : (2 : ℤ) • (v - u) = 0) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 4 := by
  have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hstep : u - v + u = v := by
    have h2' : (v - u) + (v - u) = 0 := by rwa [two_zsmul] at h2
    have : v - (u - v + u) = (v - u) + (v - u) := by abel
    rw [h2'] at this
    exact (sub_eq_zero.mp this).symm
  let f : Fin 4 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, u)
    | ⟨2, _⟩ => (false, u - v)
    | ⟨3, _⟩ => (true, v)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, huv', Ne.symm]
  · intro i
    fin_cases i <;> simp [f, biCayleyGraph]
    · right; right; abel
    · right; left; exact hstep.symm

/-- 4-cycle when `u + v = 0` (`u ≠ 0`). -/
theorem biCayley_c4_of_u_add_v {u v : A} (hu : u ≠ 0) (huv : u + v = 0) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 4 := by
  have hv : v = -u := eq_neg_of_add_eq_zero_right huv
  let f : Fin 4 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, 0)
    | ⟨2, _⟩ => (false, -u)
    | ⟨3, _⟩ => (true, -u)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  · intro i
    fin_cases i <;> simp [f, biCayleyGraph]
    · right; left; abel
    · right; right; rw [hv]

/-- 4-cycle when `v = 2 • u` (`u ≠ 0`). -/
theorem biCayley_c4_of_v_eq_two_u {u v : A} (hu : u ≠ 0) (hv : v = (2 : ℤ) • u) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 4 := by
  let f : Fin 4 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, u)
    | ⟨2, _⟩ => (false, -u)
    | ⟨3, _⟩ => (true, 0)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  · intro i
    fin_cases i <;> simp [f, biCayleyGraph]
    · right; right; rw [hv, two_zsmul]; abel
    · right; left; abel

/-- 4-cycle when `u = 2 • v` (`v ≠ 0`). -/
theorem biCayley_c4_of_u_eq_two_v {u v : A} (hv : v ≠ 0) (hu : u = (2 : ℤ) • v) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 4 := by
  let f : Fin 4 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, v)
    | ⟨2, _⟩ => (false, -v)
    | ⟨3, _⟩ => (true, 0)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  · intro i
    fin_cases i <;> simp [f, biCayleyGraph]
    · right; left; rw [hu, two_zsmul]; abel
    · right; right; abel

/-- 8-cycle `ababcbac` when `3 • u = 0`. -/
theorem biCayley_c8_of_three_u {u v : A} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (h2u : (2 : ℤ) • u ≠ 0) (hadd : u + v ≠ 0) (h3u : (3 : ℤ) • u = 0) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 8 := by
  have h2u_eq : -(2 : ℤ) • u = u := by
    have : (-(2 : ℤ)) • u + (3 : ℤ) • u = (1 : ℤ) • u := by rw [← add_zsmul]; norm_num
    rw [h3u, add_zero, one_zsmul] at this; exact this
  let f : Fin 8 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, 0)
    | ⟨2, _⟩ => (false, -u)
    | ⟨3, _⟩ => (true, -u)
    | ⟨4, _⟩ => (false, u)
    | ⟨5, _⟩ => (true, u + v)
    | ⟨6, _⟩ => (false, v)
    | ⟨7, _⟩ => (true, v)
  have h1 : -u ≠ u := fun h => h2u (by rw [two_zsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm)
  have h2 : -u ≠ v := fun h => hadd (by rw [← h]; abel)
  have h3 : u + v ≠ -u := fun h => huv (by
    have hvu : v = -(2 : ℤ) • u := by
      have : v = -u - u := eq_sub_of_add_eq' h
      rw [this, neg_zsmul, two_zsmul]; abel
    rw [h2u_eq] at hvu; exact hvu.symm)
  have h4 : u + v ≠ v := fun h => hu (by
    have : u + v - v = 0 := sub_eq_zero.mpr h
    simpa using this)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  · intro i
    fin_cases i <;> simp [f, biCayleyGraph]
    · right; left; abel
    · right; left
      have h3' : u + u + u = 0 := by
        have : (3 : ℤ) • u = u + u + u := by
          rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, two_zsmul, one_zsmul]
        exact this.symm.trans h3u
      calc -u = -u + (u + u + u) := by rw [h3', add_zero]
        _ = u + u := by abel
    · right; left; abel

/-- 8-cycle `abcbcbac` when `v = 3 • u`. -/
theorem biCayley_c8_of_v_eq_three_u {u v : A}
    (h1 : (1 : ℤ) • u ≠ 0) (h2 : (2 : ℤ) • u ≠ 0)
    (h3 : (3 : ℤ) • u ≠ 0) (h4 : (4 : ℤ) • u ≠ 0) (hv : v = (3 : ℤ) • u) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 8 := by
  let cs : Fin 8 → Bool × ℤ × ℤ
    | ⟨0, _⟩ => (false, 0, 0)
    | ⟨1, _⟩ => (true, 0, 0)
    | ⟨2, _⟩ => (false, -1, 0)
    | ⟨3, _⟩ => (true, -1, 1)
    | ⟨4, _⟩ => (false, -2, 1)
    | ⟨5, _⟩ => (true, -2, 2)
    | ⟨6, _⟩ => (false, -3, 2)
    | ⟨7, _⟩ => (true, -3, 2)
  have hcs_adj : ∀ i : Fin 8,
      let p := cs i
      let q := cs ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
      (p.1 = false ∧ q.1 = true ∧
        ((q.2.1 - p.2.1 = 0 ∧ q.2.2 - p.2.2 = 0) ∨
         (q.2.1 - p.2.1 = 1 ∧ q.2.2 - p.2.2 = 0) ∨
         (q.2.1 - p.2.1 = 0 ∧ q.2.2 - p.2.2 = 1))) ∨
      (p.1 = true ∧ q.1 = false ∧
        ((p.2.1 - q.2.1 = 0 ∧ p.2.2 - q.2.2 = 0) ∨
         (p.2.1 - q.2.1 = 1 ∧ p.2.2 - q.2.2 = 0) ∨
         (p.2.1 - q.2.1 = 0 ∧ p.2.2 - q.2.2 = 1))) := by decide
  have hcs_diff : ∀ i j : Fin 8, i ≠ j → (cs i).1 = (cs j).1 →
      ((cs i).2.1 - (cs j).2.1) + 3 * ((cs i).2.2 - (cs j).2.2) ∈
        ([-4, -3, -2, -1, 1, 2, 3, 4] : List ℤ) := by decide
  refine biCayley_cycle_of_coords (by omega) cs hcs_adj ?_
  intro i j hij hside heq
  have hcomb : ((cs i).2.1 - (cs j).2.1) • u + ((cs i).2.2 - (cs j).2.2) • v =
      (((cs i).2.1 - (cs j).2.1) + 3 * ((cs i).2.2 - (cs j).2.2)) • u := by
    rw [hv, ← mul_zsmul, ← add_zsmul, mul_comm]
  rw [hcomb] at heq
  have hmem := hcs_diff i j hij hside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm] at heq
  · exact h4 (neg_eq_zero.mp (by rwa [neg_zsmul] at heq))
  · exact h3 (neg_eq_zero.mp (by rwa [neg_zsmul] at heq))
  · exact h2 (neg_eq_zero.mp (by rwa [neg_zsmul] at heq))
  · exact h1 (neg_eq_zero.mp (by rwa [neg_zsmul] at heq))
  · exact h1 heq
  · exact h2 heq
  · exact h3 heq
  · exact h4 heq

/-- 8-cycle `abcbacac` when `v = -(2 • u)`. -/
theorem biCayley_c8_of_v_eq_neg_two_u {u v : A}
    (h1 : (1 : ℤ) • u ≠ 0) (h2 : (2 : ℤ) • u ≠ 0)
    (h3 : (3 : ℤ) • u ≠ 0) (h4 : (4 : ℤ) • u ≠ 0) (hv : v = -(2 : ℤ) • u) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 8 := by
  let f : Fin 8 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, 0)
    | ⟨2, _⟩ => (false, (-1 : ℤ) • u)
    | ⟨3, _⟩ => (true, (-3 : ℤ) • u)
    | ⟨4, _⟩ => (false, (-4 : ℤ) • u)
    | ⟨5, _⟩ => (true, (-4 : ℤ) • u)
    | ⟨6, _⟩ => (false, (-2 : ℤ) • u)
    | ⟨7, _⟩ => (true, (-2 : ℤ) • u)
  let c : Fin 8 → ℤ
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -3
    | ⟨4, _⟩ => -4 | ⟨5, _⟩ => -4 | ⟨6, _⟩ => -2 | ⟨7, _⟩ => -2
  have hc_diff : ∀ i j : Fin 8, i ≠ j → (f i).1 = (f j).1 →
      c i - c j ∈ ([-4, -3, -2, -1, 1, 2, 3, 4] : List ℤ) := by decide
  have hf_val : ∀ i : Fin 8, (f i).2 = c i • u := by
    intro i; fin_cases i <;> simp [f, c]
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hside : (f i).1 = (f j).1 := congrArg Prod.fst hij
    have hval : c i • u = c j • u := by rw [← hf_val i, ← hf_val j]; exact congrArg Prod.snd hij
    have hsub : (c i - c j) • u = 0 := by rw [sub_zsmul, hval, sub_self]
    have hmem := hc_diff i j hne hside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm] at hsub
    · exact h4 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h3 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h2 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h1 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h1 hsub
    · exact h2 hsub
    · exact h3 hsub
    · exact h4 hsub
  · intro i
    have hv' : v = (-2 : ℤ) • u := by simpa [neg_zsmul] using hv
    fin_cases i <;> simp [f, biCayleyGraph, hv'] <;>
      first
        | (right; left; rw [← add_zsmul]; norm_num)
        | (right; right; rw [← add_zsmul]; norm_num)
        | (right; left; simp)
        | (right; right; simp)

/-- 8-cycle `ababacbc` when `u = -(2 • v)`. -/
theorem biCayley_c8_of_u_eq_neg_two_v {u v : A}
    (h1 : (1 : ℤ) • v ≠ 0) (h2 : (2 : ℤ) • v ≠ 0)
    (h3 : (3 : ℤ) • v ≠ 0) (h4 : (4 : ℤ) • v ≠ 0) (hu : u = -(2 : ℤ) • v) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 8 := by
  let f : Fin 8 → Bool × A
    | ⟨0, _⟩ => (false, 0)
    | ⟨1, _⟩ => (true, 0)
    | ⟨2, _⟩ => (false, (2 : ℤ) • v)
    | ⟨3, _⟩ => (true, (2 : ℤ) • v)
    | ⟨4, _⟩ => (false, (4 : ℤ) • v)
    | ⟨5, _⟩ => (true, (4 : ℤ) • v)
    | ⟨6, _⟩ => (false, (3 : ℤ) • v)
    | ⟨7, _⟩ => (true, (1 : ℤ) • v)
  let c : Fin 8 → ℤ
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 1
  have hc_diff : ∀ i j : Fin 8, i ≠ j → (f i).1 = (f j).1 →
      c i - c j ∈ ([-4, -3, -2, -1, 1, 2, 3, 4] : List ℤ) := by decide
  have hf_val : ∀ i : Fin 8, (f i).2 = c i • v := by
    intro i; fin_cases i <;> simp [f, c]
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hside : (f i).1 = (f j).1 := congrArg Prod.fst hij
    have hval : c i • v = c j • v := by rw [← hf_val i, ← hf_val j]; exact congrArg Prod.snd hij
    have hsub : (c i - c j) • v = 0 := by rw [sub_zsmul, hval, sub_self]
    have hmem := hc_diff i j hne hside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm] at hsub
    · exact h4 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h3 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h2 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h1 (neg_eq_zero.mp (by rwa [neg_zsmul] at hsub))
    · exact h1 hsub
    · exact h2 hsub
    · exact h3 hsub
    · exact h4 hsub
  · intro i
    have hu' : u = (-2 : ℤ) • v := by simpa [neg_zsmul] using hu
    fin_cases i <;> simp [f, biCayleyGraph, hu'] <;>
      first
        | (right; left; rw [← add_zsmul]; norm_num)
        | (right; right; rw [← add_zsmul]; norm_num)
        | (right; left; simp)
        | (right; right; simp)

/-- Universal generic 16-cycle `ab ac ab cb ca ba ba bc` via fast coordinate verification. -/
theorem biCayley_c16_generic {u v : A}
    (h01 : v ≠ 0) (h02 : (2 : ℤ) • v ≠ 0)
    (h10 : u ≠ 0) (h20 : (2 : ℤ) • u ≠ 0) (h30 : (3 : ℤ) • u ≠ 0)
    (h1m1 : u - v ≠ 0) (h11 : u + v ≠ 0)
    (h2m2 : (2 : ℤ) • (v - u) ≠ 0)
    (h1m2 : u - (2 : ℤ) • v ≠ 0) (h2m1 : (2 : ℤ) • u - v ≠ 0)
    (h12 : u + (2 : ℤ) • v ≠ 0) (h21 : (2 : ℤ) • u + v ≠ 0)
    (h3m1 : (3 : ℤ) • u - v ≠ 0) :
    HasSimpleCycle (biCayleyGraph A 0 u v) 16 := by
  let cs : Fin 16 → Bool × ℤ × ℤ
    | ⟨0, _⟩  => (false, 0, 0)
    | ⟨1, _⟩  => (true, 0, 0)
    | ⟨2, _⟩  => (false, -1, 0)
    | ⟨3, _⟩  => (true, -1, 0)
    | ⟨4, _⟩  => (false, -1, -1)
    | ⟨5, _⟩  => (true, -1, -1)
    | ⟨6, _⟩  => (false, -2, -1)
    | ⟨7, _⟩  => (true, -2, 0)
    | ⟨8, _⟩  => (false, -3, 0)
    | ⟨9, _⟩  => (true, -3, 1)
    | ⟨10, _⟩ => (false, -3, 1)
    | ⟨11, _⟩ => (true, -2, 1)
    | ⟨12, _⟩ => (false, -2, 1)
    | ⟨13, _⟩ => (true, -1, 1)
    | ⟨14, _⟩ => (false, -1, 1)
    | ⟨15, _⟩ => (true, 0, 1)
  have hcs_adj : ∀ i : Fin 16,
      let p := cs i
      let q := cs ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
      (p.1 = false ∧ q.1 = true ∧
        ((q.2.1 - p.2.1 = 0 ∧ q.2.2 - p.2.2 = 0) ∨
         (q.2.1 - p.2.1 = 1 ∧ q.2.2 - p.2.2 = 0) ∨
         (q.2.1 - p.2.1 = 0 ∧ q.2.2 - p.2.2 = 1))) ∨
      (p.1 = true ∧ q.1 = false ∧
        ((p.2.1 - q.2.1 = 0 ∧ p.2.2 - q.2.2 = 0) ∨
         (p.2.1 - q.2.1 = 1 ∧ p.2.2 - q.2.2 = 0) ∨
         (p.2.1 - q.2.1 = 0 ∧ p.2.2 - q.2.2 = 1))) := by decide
  let allowed : List (ℤ × ℤ) :=
    [(0, 1), (0, -1), (0, 2), (0, -2),
     (1, 0), (-1, 0), (2, 0), (-2, 0), (3, 0), (-3, 0),
     (1, -1), (-1, 1), (1, 1), (-1, -1),
     (2, -2), (-2, 2), (1, -2), (-1, 2), (2, -1), (-2, 1),
     (1, 2), (-1, -2), (2, 1), (-2, -1), (3, -1), (-3, 1)]
  have hcs_diff : ∀ i j : Fin 16, i ≠ j → (cs i).1 = (cs j).1 →
      ((cs i).2.1 - (cs j).2.1, (cs i).2.2 - (cs j).2.2) ∈ allowed := by decide
  have hall_nz : ∀ p ∈ allowed, p.1 • u + p.2 • v ≠ 0 := by
    intro p hp heq
    have hneg_zero : ∀ x : A, -x = 0 → x = 0 := fun x hx => neg_eq_zero.mp hx
    simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h01 (by simpa using heq)
    · exact h01 (hneg_zero _ (by simpa using heq))
    · exact h02 (by simpa using heq)
    · exact h02 (hneg_zero _ (by simpa [neg_zsmul] using heq))
    · exact h10 (by simpa using heq)
    · exact h10 (hneg_zero _ (by simpa using heq))
    · exact h20 (by simpa using heq)
    · exact h20 (hneg_zero _ (by simpa [neg_zsmul] using heq))
    · exact h30 (by simpa using heq)
    · exact h30 (hneg_zero _ (by simpa [neg_zsmul] using heq))
    · exact h1m1 (by simpa [sub_eq_add_neg] using heq)
    · exact h1m1 (hneg_zero _ (by
        have h' : -(u - v) = (-1 : ℤ) • u + (1 : ℤ) • v := by simp; abel
        exact h'.trans heq))
    · exact h11 (by simpa using heq)
    · exact h11 (hneg_zero _ (by
        have h' : -(u + v) = (-1 : ℤ) • u + (-1 : ℤ) • v := by simp; abel
        exact h'.trans heq))
    · exact h2m2 (hneg_zero _ (by
        have h' : -((2 : ℤ) • (v - u)) = (2 : ℤ) • u + (-2 : ℤ) • v := by
          simp only [zsmul_sub, neg_zsmul]; abel
        exact h'.trans heq))
    · exact h2m2 (by
        have h' : (2 : ℤ) • (v - u) = (-2 : ℤ) • u + (2 : ℤ) • v := by
          simp only [zsmul_sub, neg_zsmul]; abel
        exact h'.trans heq)
    · exact h1m2 (by
        have h' : u - (2 : ℤ) • v = (1 : ℤ) • u + (-2 : ℤ) • v := by
          simp only [one_zsmul, neg_zsmul]; abel
        exact h'.trans heq)
    · exact h1m2 (hneg_zero _ (by
        have h' : -(u - (2 : ℤ) • v) = (-1 : ℤ) • u + (2 : ℤ) • v := by
          simp only [neg_zsmul, one_zsmul]; abel
        exact h'.trans heq))
    · exact h2m1 (by
        have h' : (2 : ℤ) • u - v = (2 : ℤ) • u + (-1 : ℤ) • v := by
          simp only [neg_zsmul, one_zsmul]; abel
        exact h'.trans heq)
    · exact h2m1 (hneg_zero _ (by
        have h' : -((2 : ℤ) • u - v) = (-2 : ℤ) • u + (1 : ℤ) • v := by
          simp only [neg_zsmul, one_zsmul]; abel
        exact h'.trans heq))
    · exact h12 (by simpa using heq)
    · exact h12 (hneg_zero _ (by
        have h' : -(u + (2 : ℤ) • v) = (-1 : ℤ) • u + (-2 : ℤ) • v := by
          simp only [neg_zsmul, one_zsmul]; abel
        exact h'.trans heq))
    · exact h21 (by simpa using heq)
    · exact h21 (hneg_zero _ (by
        have h' : -((2 : ℤ) • u + v) = (-2 : ℤ) • u + (-1 : ℤ) • v := by
          simp only [neg_zsmul, one_zsmul]; abel
        exact h'.trans heq))
    · exact h3m1 (by
        have h' : (3 : ℤ) • u - v = (3 : ℤ) • u + (-1 : ℤ) • v := by
          simp only [neg_zsmul, one_zsmul]; abel
        exact h'.trans heq)
    · exact h3m1 (hneg_zero _ (by
        have h' : -((3 : ℤ) • u - v) = (-3 : ℤ) • u + (1 : ℤ) • v := by
          simp only [neg_zsmul, one_zsmul]; abel
        exact h'.trans heq))
  refine biCayley_cycle_of_coords (by omega) cs hcs_adj ?_
  intro i j hij hside
  exact hall_nz _ (hcs_diff i j hij hside)

/-- **MAIN THEOREM 1A (Unconditional Unbounded-n Closure of All Abelian Bi-Cayley Cubic Graphs)**:
For EVERY abelian group `A` (finite or infinite) and EVERY three pairwise distinct elements
`a₀, a₁, a₂ ∈ A`, the 3-regular bipartite graph `BiCay(A; {a₀, a₁, a₂})` contains a simple cycle
of length 4, 8, or 16. -/
theorem biCayley_abelian_has_4_8_16 {A : Type*} [AddCommGroup A] {a₀ a₁ a₂ : A}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    HasSimpleCycle (biCayleyGraph A a₀ a₁ a₂) 4 ∨
    HasSimpleCycle (biCayleyGraph A a₀ a₁ a₂) 8 ∨
    HasSimpleCycle (biCayleyGraph A a₀ a₁ a₂) 16 := by
  let u := a₁ - a₀
  let v := a₂ - a₀
  have hu : u ≠ 0 := sub_ne_zero.mpr h01.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr h02.symm
  have huv : u ≠ v := fun h => h12 (sub_left_inj.mp h)
  have h1m1 : u - v ≠ 0 := sub_ne_zero.mpr huv
  suffices hred : HasSimpleCycle (biCayleyGraph A 0 u v) 4 ∨
      HasSimpleCycle (biCayleyGraph A 0 u v) 8 ∨
      HasSimpleCycle (biCayleyGraph A 0 u v) 16 by
    rcases hred with h4 | h8 | h16
    · exact Or.inl (biCayleyGraph_shift_cycle a₀ a₁ a₂ 4 h4)
    · exact Or.inr (Or.inl (biCayleyGraph_shift_cycle a₀ a₁ a₂ 8 h8))
    · exact Or.inr (Or.inr (biCayleyGraph_shift_cycle a₀ a₁ a₂ 16 h16))
  by_cases h2u : (2 : ℤ) • u = 0
  · exact Or.inl (biCayley_c4_of_two_u hu h2u)
  by_cases h2v : (2 : ℤ) • v = 0
  · exact Or.inl (biCayley_c4_of_two_v hv h2v)
  by_cases h2vu : (2 : ℤ) • (v - u) = 0
  · exact Or.inl (biCayley_c4_of_two_vu huv h2vu)
  by_cases hadd : u + v = 0
  · exact Or.inl (biCayley_c4_of_u_add_v hu hadd)
  by_cases hv2u : (2 : ℤ) • u - v = 0
  · exact Or.inl (biCayley_c4_of_v_eq_two_u hu (sub_eq_zero.mp hv2u).symm)
  by_cases hu2v : u - (2 : ℤ) • v = 0
  · exact Or.inl (biCayley_c4_of_u_eq_two_v hv (sub_eq_zero.mp hu2v))
  by_cases h3u : (3 : ℤ) • u = 0
  · exact Or.inr (Or.inl (biCayley_c8_of_three_u hu hv huv h2u hadd h3u))
  by_cases hv3u : (3 : ℤ) • u - v = 0
  · have hv_eq : v = (3 : ℤ) • u := (sub_eq_zero.mp hv3u).symm
    have h4u : (4 : ℤ) • u ≠ 0 := by
      intro h4; apply h2vu; rw [hv_eq]
      have : (2 : ℤ) • ((3 : ℤ) • u - u) = (4 : ℤ) • u := by
        rw [zsmul_sub, ← mul_zsmul, ← sub_zsmul]; norm_num
      exact this.trans h4
    exact Or.inr (Or.inl (biCayley_c8_of_v_eq_three_u (by simpa using hu) h2u h3u h4u hv_eq))
  by_cases h2uv : (2 : ℤ) • u + v = 0
  · have hv_eq : v = -(2 : ℤ) • u := eq_neg_of_add_eq_zero_right h2uv
    have h4u : (4 : ℤ) • u ≠ 0 := by
      intro h4; apply h2v; rw [hv_eq, zsmul_neg, ← mul_zsmul]
      norm_num; exact neg_eq_zero.mpr h4
    exact Or.inr (Or.inl (biCayley_c8_of_v_eq_neg_two_u (by simpa using hu) h2u h3u h4u hv_eq))
  by_cases hu2v' : u + (2 : ℤ) • v = 0
  · have hu_eq : u = -(2 : ℤ) • v := eq_neg_of_add_eq_zero_left hu2v'
    have h3v : (3 : ℤ) • v ≠ 0 := by
      intro h3; apply huv; rw [hu_eq]
      have : -(2 : ℤ) • v - v = -((3 : ℤ) • v) := by
        rw [show (3 : ℤ) • v = (2 : ℤ) • v + v by rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, one_zsmul]]
        abel
      exact sub_eq_zero.mp (this.trans (by rw [h3, neg_zero]))
    have h4v : (4 : ℤ) • v ≠ 0 := by
      intro h4; apply h2u; rw [hu_eq, zsmul_neg, ← mul_zsmul]
      norm_num; exact neg_eq_zero.mpr h4
    exact Or.inr (Or.inl (biCayley_c8_of_u_eq_neg_two_v (by simpa using hv) h2v h3v h4v hu_eq))
  exact Or.inr (Or.inr (biCayley_c16_generic hv h2v hu h2u h3u h1m1 hadd h2vu hu2v hv2u hu2v' h2uv hv3u))

/-- **MAIN THEOREM 1B**: Every abelian bi-Cayley cubic graph satisfies the Erdős–Gyárfás Conjecture. -/
theorem biCayley_abelian_erdos_gyarfas {A : Type*} [AddCommGroup A] {a₀ a₁ a₂ : A}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    HasPow2Cycle (biCayleyGraph A a₀ a₁ a₂) := by
  rcases biCayley_abelian_has_4_8_16 h01 h02 h12 with h4 | h8 | h16
  · exact ⟨2, by omega, by simpa using h4⟩
  · exact ⟨3, by omega, by simpa using h8⟩
  · exact ⟨4, by omega, by simpa using h16⟩

end BiCayleyClosure

/-! ## Section 3: Unconditional Normal 2-Subgroup Lifting (All Groups, Including Cubic) -/

section NormalTwoSubgroupLift

/-- **MAIN THEOREM 2 (Unconditional Normal 2-Subgroup Lifting for All Cayley Graphs)**:
Let `P ◁ G` be a normal subgroup of any group `G` such that every element of `P` has order
dividing a power of 2 (in particular, any finite 2-subgroup `P`). If a word `w : List G` of
length `2^k` (`k ≥ 2`) with letters in `S` projects to a simple `2^k`-cycle in `G ⧸ P`, then
`Cay(G, S)` contains a simple cycle of length `2^(k + r)` for some `r ≥ 0`. -/
theorem normal_two_subgroup_lift_pow2_cycle {G : Type*} [Group G] {S : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hOne : (1 : G) ∉ S)
    (P : Subgroup G) [P.Normal]
    (hP2 : ∀ p ∈ P, ∃ r : ℕ, p ^ (2 ^ r) = 1)
    (k : ℕ) (hk : 2 ≤ k)
    (w : List G) (hw_len : w.length = 2 ^ k)
    (hw_mem : ∀ g ∈ w, g ∈ S)
    (hw_closed : w.prod ∈ P)
    (hw_proj_inj : Function.Injective
      (fun i : Fin w.length => (QuotientGroup.mk (s := P) (prefixProd w i.val)))) :
    HasPow2Cycle (cayleyGraph G S hSymm hOne) := by
  have hex : ∃ r : ℕ, w.prod ^ (2 ^ r) = 1 := hP2 w.prod hw_closed
  classical
  let r := Nat.find hex
  have hr : w.prod ^ (2 ^ r) = 1 := Nat.find_spec hex
  have hr_min : ∀ t < r, w.prod ^ (2 ^ t) ≠ 1 := fun t ht => Nat.find_min hex ht
  have hpow_inj : ∀ j₁ j₂ : ℕ, j₁ < 2 ^ r → j₂ < 2 ^ r →
      w.prod ^ j₁ = w.prod ^ j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ j₁ hj₂ hj₁ heq.symm (Ne.symm hne) (by omega)
    have hd_pos : 0 < j₂ - j₁ := by omega
    have hd_lt : j₂ - j₁ < 2 ^ r := by omega
    have hpow_d : w.prod ^ (j₂ - j₁) = 1 := by
      have : w.prod ^ j₁ * w.prod ^ (j₂ - j₁) = w.prod ^ j₁ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, heq]
      exact mul_left_cancel this
    have hord_dvd_r : orderOf w.prod ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hr
    have hord_dvd_d : orderOf w.prod ∣ (j₂ - j₁) := orderOf_dvd_of_pow_eq_one hpow_d
    have hord_le_d : orderOf w.prod ≤ j₂ - j₁ := Nat.le_of_dvd hd_pos hord_dvd_d
    have hord_lt_r : orderOf w.prod < 2 ^ r := lt_of_le_of_lt hord_le_d hd_lt
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd_r with ⟨t, ht_le, hord_eq⟩
    have ht_lt : t < r := by
      by_contra hge
      have hteq : t = r := by omega
      rw [hteq] at hord_eq
      omega
    have hpow_t : w.prod ^ (2 ^ t) = 1 := by rw [← hord_eq]; exact pow_orderOf_eq_one w.prod
    exact hr_min t ht_lt hpow_t
  let W : List G := (List.replicate (2 ^ r) w).flatten
  have hW_len : W.length = 2 ^ (k + r) := by
    simp [W, List.length_flatten, List.map_replicate, List.sum_replicate, hw_len, pow_add, mul_comm]
  have hW_mem : ∀ g ∈ W, g ∈ S := by
    intro g hg
    rw [List.mem_flatten] at hg
    rcases hg with ⟨l, hl, hgl⟩
    rw [List.mem_replicate] at hl
    exact hw_mem g (hl.2 ▸ hgl)
  have hW_prod : W.prod = 1 := by
    simp [W, List.prod_flatten, List.map_replicate, List.prod_replicate, hr]
  have htake_rep : ∀ (q m : ℕ) (hm : m < w.length) (hq : q < 2 ^ r),
      prefixProd W (q * w.length + m) = w.prod ^ q * prefixProd w m := by
    intro q m hm hq
    have hsplit : W.take (q * w.length + m) =
        (List.replicate q w).flatten ++ w.take m := by
      have hdecomp : 2 ^ r = q + 1 + (2 ^ r - q - 1) := by omega
      have hW_eq : W = (List.replicate q w).flatten ++ (w ++ (List.replicate (2 ^ r - q - 1) w).flatten) := by
        simp only [W]
        conv_lhs => rw [hdecomp, List.replicate_add, List.replicate_add, List.flatten_append,
          List.flatten_append, List.replicate_one, List.flatten_singleton, List.append_assoc]
      have hlen_q : (List.replicate q w).flatten.length = q * w.length := by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate]
      rw [hW_eq, List.take_append, hlen_q, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_append_of_le_length (le_of_lt hm)]
    simp only [prefixProd, hsplit, List.prod_append, List.prod_flatten, List.map_replicate,
      List.prod_replicate]
  have hW_inj : Function.Injective (fun i : Fin W.length => prefixProd W i.val) := by
    intro i j hij
    have hw_pos : 0 < w.length := by rw [hw_len]; positivity
    have hW_mul : W.length = 2 ^ r * w.length := by rw [hW_len, hw_len, pow_add, mul_comm]
    let qi := i.val / w.length
    let mi := i.val % w.length
    let qj := j.val / w.length
    let mj := j.val % w.length
    have hqi : qi < 2 ^ r := Nat.div_lt_of_lt_mul (by
      have hi : i.val < 2 ^ r * w.length := hW_mul ▸ i.isLt
      rwa [mul_comm])
    have hqj : qj < 2 ^ r := Nat.div_lt_of_lt_mul (by
      have hj : j.val < 2 ^ r * w.length := hW_mul ▸ j.isLt
      rwa [mul_comm])
    have hmi : mi < w.length := Nat.mod_lt _ hw_pos
    have hmj : mj < w.length := Nat.mod_lt _ hw_pos
    have hi_eq : i.val = qi * w.length + mi := by
      rw [mul_comm]; exact (Nat.div_add_mod i.val w.length).symm
    have hj_eq : j.val = qj * w.length + mj := by
      rw [mul_comm]; exact (Nat.div_add_mod j.val w.length).symm
    dsimp only at hij
    rw [hi_eq, hj_eq, htake_rep qi mi hmi hqi, htake_rep qj mj hmj hqj] at hij
    have hproj : QuotientGroup.mk (s := P) (prefixProd w mi) =
        QuotientGroup.mk (s := P) (prefixProd w mj) := by
      have h1 : QuotientGroup.mk (s := P) (w.prod ^ qi) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (P.pow_mem hw_closed qi)
      have h2 : QuotientGroup.mk (s := P) (w.prod ^ qj) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (P.pow_mem hw_closed qj)
      have hmk := congrArg (QuotientGroup.mk (s := P)) hij
      simp only [QuotientGroup.mk_mul, h1, h2, one_mul] at hmk
      exact hmk
    have hm_eq : mi = mj := by
      have hfin : (⟨mi, hmi⟩ : Fin w.length) = ⟨mj, hmj⟩ := hw_proj_inj hproj
      exact congrArg Fin.val hfin
    rw [hm_eq] at hij
    have hq_eq : qi = qj := hpow_inj qi qj hqi hqj (mul_right_cancel hij)
    exact Fin.ext (by rw [hi_eq, hj_eq, hq_eq, hm_eq])
  refine ⟨k + r, by omega, ?_⟩
  rw [← hW_len]
  have hlen3 : 3 ≤ W.length := by
    rw [hW_len]
    have h1 : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
    rw [pow_add]
    nlinarith
  exact cayleyGraph_hasSimpleCycle_of_word hSymm hOne W hlen3 hW_mem hW_prod hW_inj

/-- Corollary for any finite normal 2-subgroup `P ◁ G` with `|P| = 2^m`. -/
theorem normal_finite_two_group_lift_pow2_cycle {G : Type*} [Group G] {S : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hOne : (1 : G) ∉ S)
    (P : Subgroup G) [P.Normal] [Fintype P] (m : ℕ) (hcard : Fintype.card P = 2 ^ m)
    (k : ℕ) (hk : 2 ≤ k)
    (w : List G) (hw_len : w.length = 2 ^ k)
    (hw_mem : ∀ g ∈ w, g ∈ S) (hw_closed : w.prod ∈ P)
    (hw_proj_inj : Function.Injective
      (fun i : Fin w.length => (QuotientGroup.mk (s := P) (prefixProd w i.val)))) :
    HasPow2Cycle (cayleyGraph G S hSymm hOne) := by
  refine normal_two_subgroup_lift_pow2_cycle hSymm hOne P ?_ k hk w hw_len hw_mem hw_closed hw_proj_inj
  intro p hp
  refine ⟨m, ?_⟩
  have h1 : (⟨p, hp⟩ : P) ^ Fintype.card P = 1 := pow_card_eq_one
  rw [hcard] at h1
  exact congrArg Subtype.val h1

end NormalTwoSubgroupLift

/-! ## Section 4: Unconditional General Abelian Figure-Eight Lifting (Even & Odd Order) -/

section AbelianFigureEightLift

/-- Word reversal + elementwise inversion: `(invWord w).prod = w.prod⁻¹`. -/
def invWord {G : Type*} [Group G] (w : List G) : List G :=
  (w.map (·⁻¹)).reverse

lemma invWord_length {G : Type*} [Group G] (w : List G) : (invWord w).length = w.length := by
  simp [invWord]

lemma invWord_mem {G : Type*} [Group G] {S : Set G} (hSymm : ∀ s ∈ S, s⁻¹ ∈ S)
    {w : List G} (hw : ∀ g ∈ w, g ∈ S) : ∀ g ∈ invWord w, g ∈ S := by
  intro g hg
  simp only [invWord, List.mem_reverse, List.mem_map] at hg
  rcases hg with ⟨x, hx, rfl⟩
  exact hSymm x (hw x hx)

lemma invWord_prod {G : Type*} [Group G] (w : List G) : (invWord w).prod = w.prod⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons x xs ih =>
    simp only [invWord, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, mul_inv_rev]
    rw [← ih]; rfl

lemma prefixProd_invWord {G : Type*} [Group G] (w : List G) (i : ℕ) :
    prefixProd (invWord w) i = w.prod⁻¹ * prefixProd w (w.length - i) := by
  have htake : (invWord w).take i = invWord (w.drop (w.length - i)) := by
    simp only [invWord, List.take_reverse, List.length_map, List.map_drop]
  have hsplit : w.take (w.length - i) ++ w.drop (w.length - i) = w := List.take_append_drop _ _
  have hprod : (w.take (w.length - i)).prod * (w.drop (w.length - i)).prod = w.prod := by
    rw [← List.prod_append, hsplit]
  simp only [prefixProd, htake, invWord_prod]
  calc (w.drop (w.length - i)).prod⁻¹
      = (w.drop (w.length - i)).prod⁻¹ * ((w.take (w.length - i)).prod⁻¹ * (w.take (w.length - i)).prod) := by
        rw [inv_mul_cancel, mul_one]
    _ = ((w.take (w.length - i)).prod * (w.drop (w.length - i)).prod)⁻¹ * (w.take (w.length - i)).prod := by
        rw [mul_inv_rev, mul_assoc]
    _ = w.prod⁻¹ * (w.take (w.length - i)).prod := by rw [hprod]

lemma prefixProd_append_left {G : Type*} [Group G] (u v : List G) (i : ℕ) (hi : i ≤ u.length) :
    prefixProd (u ++ v) i = prefixProd u i := by
  simp [prefixProd, List.take_append_of_le_length hi]

lemma prefixProd_append_right {G : Type*} [Group G] (u v : List G) (j : ℕ) :
    prefixProd (u ++ v) (u.length + j) = u.prod * prefixProd v j := by
  simp [prefixProd, List.take_append]

/-- **MAIN THEOREM 3 (Unconditional General Abelian Figure-Eight Lifting — Even & Odd Order)**:
Let `A ◁ G` be ANY normal abelian subgroup of ANY group `G` (even or odd order, finite or infinite).
Suppose two words `α, β : List G` of length `2^k` (`k ≥ 2`) with letters in `S` project to two
simple `2^k`-cycles in `G ⧸ A` that intersect ONLY at `1 : G ⧸ A`. Then `Cay(G, S)` contains a
simple cycle of length `2^k`, `2^(k+1)`, or `2^(k+2)`! -/
theorem abelian_figure_eight_lift_pow2_cycle {G : Type*} [Group G] {S : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hOne : (1 : G) ∉ S)
    (A : Subgroup G) [A.Normal]
    (hA_comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (k : ℕ) (hk : 2 ≤ k)
    (α β : List G) (hα_len : α.length = 2 ^ k) (hβ_len : β.length = 2 ^ k)
    (hα_mem : ∀ g ∈ α, g ∈ S) (hβ_mem : ∀ g ∈ β, g ∈ S)
    (hα_closed : α.prod ∈ A) (hβ_closed : β.prod ∈ A)
    (hα_inj : Function.Injective (fun i : Fin α.length => QuotientGroup.mk (s := A) (prefixProd α i.val)))
    (hβ_inj : Function.Injective (fun i : Fin β.length => QuotientGroup.mk (s := A) (prefixProd β i.val)))
    (hdisj : ∀ (i : Fin α.length) (j : Fin β.length), 0 < i.val → 0 < j.val →
      QuotientGroup.mk (s := A) (prefixProd α i.val) ≠ QuotientGroup.mk (s := A) (prefixProd β j.val)) :
    HasPow2Cycle (cayleyGraph G S hSymm hOne) := by
  have hL : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have haA : QuotientGroup.mk (s := A) α.prod = 1 := (QuotientGroup.eq_one_iff _).mpr hα_closed
  have hbA : QuotientGroup.mk (s := A) β.prod = 1 := (QuotientGroup.eq_one_iff _).mpr hβ_closed
  have hα_ne1 : ∀ (t : ℕ) (ht : t < α.length), 0 < t →
      QuotientGroup.mk (s := A) (prefixProd α t) ≠ 1 := by
    intro t ht hpos heq
    have h0 : QuotientGroup.mk (s := A) (prefixProd α 0) = 1 := by simp [prefixProd_zero]
    have hfin : (⟨t, ht⟩ : Fin α.length) = ⟨0, by omega⟩ := hα_inj (heq.trans h0.symm)
    exact Nat.ne_of_gt hpos (congrArg Fin.val hfin)
  have hβ_ne1 : ∀ (t : ℕ) (ht : t < β.length), 0 < t →
      QuotientGroup.mk (s := A) (prefixProd β t) ≠ 1 := by
    intro t ht hpos heq
    have h0 : QuotientGroup.mk (s := A) (prefixProd β 0) = 1 := by simp [prefixProd_zero]
    have hfin : (⟨t, ht⟩ : Fin β.length) = ⟨0, by omega⟩ := hβ_inj (heq.trans h0.symm)
    exact Nat.ne_of_gt hpos (congrArg Fin.val hfin)
  have hdisj' : ∀ (s t : ℕ) (hs : s < α.length) (ht : t < β.length), 0 < s → 0 < t →
      QuotientGroup.mk (s := A) (prefixProd α s) ≠ QuotientGroup.mk (s := A) (prefixProd β t) :=
    fun s t hs ht hsp htp => hdisj ⟨s, hs⟩ ⟨t, ht⟩ hsp htp
  -- Case 1: α.prod = 1
  by_cases ha1 : α.prod = 1
  · refine ⟨k, hk, ?_⟩
    rw [← hα_len]
    refine cayleyGraph_hasSimpleCycle_of_word hSymm hOne α (by omega) hα_mem ha1 ?_
    intro i j hij
    exact hα_inj (congrArg (QuotientGroup.mk (s := A)) hij)
  -- Case 2: β.prod = 1
  by_cases hb1 : β.prod = 1
  · refine ⟨k, hk, ?_⟩
    rw [← hβ_len]
    refine cayleyGraph_hasSimpleCycle_of_word hSymm hOne β (by omega) hβ_mem hb1 ?_
    intro i j hij
    exact hβ_inj (congrArg (QuotientGroup.mk (s := A)) hij)
  -- Case 3: α.prod = β.prod => W = α ++ invWord β (length 2^(k+1))
  by_cases hab : α.prod = β.prod
  · let W := α ++ invWord β
    have hW_len : W.length = 2 ^ (k + 1) := by
      simp [W, invWord_length, hα_len, hβ_len, pow_succ, mul_two]
    have hW_mem : ∀ g ∈ W, g ∈ S := fun g hg =>
      (List.mem_append.mp hg).elim (hα_mem g) (invWord_mem hSymm hβ_mem g)
    have hW_prod : W.prod = 1 := by
      simp [W, List.prod_append, invWord_prod, hab]
    have hW_inj : Function.Injective (fun i : Fin W.length => prefixProd W i.val) := by
      intro i j hij
      dsimp only at hij
      have hW_sum : W.length = α.length + β.length := by simp [W, invWord_length]
      have hi_lt : i.val < α.length + β.length := hW_sum ▸ i.isLt
      have hj_lt : j.val < α.length + β.length := hW_sum ▸ j.isLt
      by_cases hi : i.val < α.length <;> by_cases hj : j.val < α.length
      · rw [prefixProd_append_left α (invWord β) i.val (le_of_lt hi),
            prefixProd_append_left α (invWord β) j.val (le_of_lt hj)] at hij
        have hfin : (⟨i.val, hi⟩ : Fin α.length) = ⟨j.val, hj⟩ :=
          hα_inj (congrArg (QuotientGroup.mk (s := A)) hij)
        exact Fin.ext (congrArg Fin.val hfin)
      · have hj' : j.val - α.length < β.length := by omega
        rw [prefixProd_append_left α (invWord β) i.val (le_of_lt hi)] at hij
        have hj_split : j.val = α.length + (j.val - α.length) := by omega
        rw [hj_split, prefixProd_append_right α (invWord β), prefixProd_invWord β,
            ← mul_assoc, hab, mul_inv_cancel, one_mul] at hij
        by_cases hj0 : j.val - α.length = 0
        · rw [hj0, Nat.sub_zero, prefixProd_length] at hij
          by_cases hi0 : i.val = 0
          · rw [hi0, prefixProd_zero] at hij; exact absurd hij.symm hb1
          · have hmk := congrArg (QuotientGroup.mk (s := A)) hij
            rw [hbA] at hmk
            exact absurd hmk (hα_ne1 i.val hi (Nat.pos_of_ne_zero hi0))
        · have hk_pos : 0 < β.length - (j.val - α.length) := by omega
          have hk_lt : β.length - (j.val - α.length) < β.length := by omega
          by_cases hi0 : i.val = 0
          · rw [hi0, prefixProd_zero] at hij
            have hmk := congrArg (QuotientGroup.mk (s := A)) hij.symm
            simp only [QuotientGroup.mk_one] at hmk
            exact absurd hmk (hβ_ne1 (β.length - (j.val - α.length)) hk_lt hk_pos)
          · exact absurd (congrArg (QuotientGroup.mk (s := A)) hij)
              (hdisj' i.val (β.length - (j.val - α.length)) hi hk_lt (Nat.pos_of_ne_zero hi0) hk_pos)
      · have hi' : i.val - α.length < β.length := by omega
        rw [prefixProd_append_left α (invWord β) j.val (le_of_lt hj)] at hij
        have hi_split : i.val = α.length + (i.val - α.length) := by omega
        rw [hi_split, prefixProd_append_right α (invWord β), prefixProd_invWord β,
            ← mul_assoc, hab, mul_inv_cancel, one_mul] at hij
        by_cases hi0 : i.val - α.length = 0
        · rw [hi0, Nat.sub_zero, prefixProd_length] at hij
          by_cases hj0 : j.val = 0
          · rw [hj0, prefixProd_zero] at hij; exact absurd hij hb1
          · have hmk := congrArg (QuotientGroup.mk (s := A)) hij.symm
            rw [hbA] at hmk
            exact absurd hmk (hα_ne1 j.val hj (Nat.pos_of_ne_zero hj0))
        · have hk_pos : 0 < β.length - (i.val - α.length) := by omega
          have hk_lt : β.length - (i.val - α.length) < β.length := by omega
          by_cases hj0 : j.val = 0
          · rw [hj0, prefixProd_zero] at hij
            have hmk := congrArg (QuotientGroup.mk (s := A)) hij
            simp only [QuotientGroup.mk_one] at hmk
            exact absurd hmk (hβ_ne1 (β.length - (i.val - α.length)) hk_lt hk_pos)
          · exact absurd (congrArg (QuotientGroup.mk (s := A)) hij.symm)
              (hdisj' j.val (β.length - (i.val - α.length)) hj hk_lt (Nat.pos_of_ne_zero hj0) hk_pos)
      · have hi' : i.val - α.length < β.length := by omega
        have hj' : j.val - α.length < β.length := by omega
        have hi_split : i.val = α.length + (i.val - α.length) := by omega
        have hj_split : j.val = α.length + (j.val - α.length) := by omega
        rw [hi_split, hj_split, prefixProd_append_right α (invWord β),
            prefixProd_append_right α (invWord β),
            prefixProd_invWord β, prefixProd_invWord β] at hij
        have heq_p := mul_left_cancel (mul_left_cancel hij)
        by_cases hi0 : i.val - α.length = 0 <;> by_cases hj0 : j.val - α.length = 0
        · exact Fin.ext (by omega)
        · rw [hi0, Nat.sub_zero, prefixProd_length] at heq_p
          have hmk := congrArg (QuotientGroup.mk (s := A)) heq_p.symm
          rw [hbA] at hmk
          exact absurd hmk (hβ_ne1 (β.length - (j.val - α.length)) (by omega) (by omega))
        · rw [hj0, Nat.sub_zero, prefixProd_length] at heq_p
          have hmk := congrArg (QuotientGroup.mk (s := A)) heq_p
          rw [hbA] at hmk
          exact absurd hmk (hβ_ne1 (β.length - (i.val - α.length)) (by omega) (by omega))
        · have hfin : (⟨β.length - (i.val - α.length), by omega⟩ : Fin β.length) =
              ⟨β.length - (j.val - α.length), by omega⟩ :=
            hβ_inj (congrArg (QuotientGroup.mk (s := A)) heq_p)
          have hv : β.length - (i.val - α.length) = β.length - (j.val - α.length) :=
            congrArg Fin.val hfin
          exact Fin.ext (by omega)
    refine ⟨k + 1, by omega, ?_⟩
    rw [← hW_len]
    exact cayleyGraph_hasSimpleCycle_of_word hSymm hOne W (by rw [hW_len, pow_succ]; omega)
      hW_mem hW_prod hW_inj
  -- Case 4: α.prod * β.prod = 1 => W = α ++ β (length 2^(k+1))
  by_cases hab_inv : α.prod * β.prod = 1
  · let W := α ++ β
    have hW_len : W.length = 2 ^ (k + 1) := by
      simp [W, hα_len, hβ_len, pow_succ, mul_two]
    have hW_mem : ∀ g ∈ W, g ∈ S := fun g hg =>
      (List.mem_append.mp hg).elim (hα_mem g) (hβ_mem g)
    have hW_prod : W.prod = 1 := by simp [W, List.prod_append, hab_inv]
    have hW_inj : Function.Injective (fun i : Fin W.length => prefixProd W i.val) := by
      intro i j hij
      dsimp only at hij
      have hW_sum : W.length = α.length + β.length := by simp [W]
      have hi_lt : i.val < α.length + β.length := hW_sum ▸ i.isLt
      have hj_lt : j.val < α.length + β.length := hW_sum ▸ j.isLt
      by_cases hi : i.val < α.length <;> by_cases hj : j.val < α.length
      · rw [prefixProd_append_left α β i.val (le_of_lt hi),
            prefixProd_append_left α β j.val (le_of_lt hj)] at hij
        have hfin : (⟨i.val, hi⟩ : Fin α.length) = ⟨j.val, hj⟩ :=
          hα_inj (congrArg (QuotientGroup.mk (s := A)) hij)
        exact Fin.ext (congrArg Fin.val hfin)
      · have hj' : j.val - α.length < β.length := by omega
        rw [prefixProd_append_left α β i.val (le_of_lt hi)] at hij
        have hj_split : j.val = α.length + (j.val - α.length) := by omega
        rw [hj_split, prefixProd_append_right α β] at hij
        have hmk := congrArg (QuotientGroup.mk (s := A)) hij
        simp only [QuotientGroup.mk_mul, haA, one_mul] at hmk
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val - α.length = 0
        · rw [hi0, hj0, prefixProd_zero, prefixProd_zero, mul_one] at hij
          exact absurd hij.symm ha1
        · rw [hi0, prefixProd_zero, QuotientGroup.mk_one] at hmk
          exact absurd hmk.symm (hβ_ne1 (j.val - α.length) hj' (Nat.pos_of_ne_zero hj0))
        · rw [hj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
          exact absurd hmk (hα_ne1 i.val hi (Nat.pos_of_ne_zero hi0))
        · exact absurd hmk (hdisj' i.val (j.val - α.length) hi hj'
            (Nat.pos_of_ne_zero hi0) (Nat.pos_of_ne_zero hj0))
      · have hi' : i.val - α.length < β.length := by omega
        rw [prefixProd_append_left α β j.val (le_of_lt hj)] at hij
        have hi_split : i.val = α.length + (i.val - α.length) := by omega
        rw [hi_split, prefixProd_append_right α β] at hij
        have hmk := congrArg (QuotientGroup.mk (s := A)) hij
        simp only [QuotientGroup.mk_mul, haA, one_mul] at hmk
        by_cases hi0 : i.val - α.length = 0 <;> by_cases hj0 : j.val = 0
        · rw [hi0, hj0, prefixProd_zero, prefixProd_zero, mul_one] at hij
          exact absurd hij ha1
        · rw [hi0, prefixProd_zero, QuotientGroup.mk_one] at hmk
          exact absurd hmk.symm (hα_ne1 j.val hj (Nat.pos_of_ne_zero hj0))
        · rw [hj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
          exact absurd hmk (hβ_ne1 (i.val - α.length) hi' (Nat.pos_of_ne_zero hi0))
        · exact absurd hmk.symm (hdisj' j.val (i.val - α.length) hj hi'
            (Nat.pos_of_ne_zero hj0) (Nat.pos_of_ne_zero hi0))
      · have hi' : i.val - α.length < β.length := by omega
        have hj' : j.val - α.length < β.length := by omega
        have hi_split : i.val = α.length + (i.val - α.length) := by omega
        have hj_split : j.val = α.length + (j.val - α.length) := by omega
        rw [hi_split, hj_split, prefixProd_append_right α β, prefixProd_append_right α β] at hij
        have heq_p := mul_left_cancel hij
        have hfin : (⟨i.val - α.length, hi'⟩ : Fin β.length) = ⟨j.val - α.length, hj'⟩ :=
          hβ_inj (congrArg (QuotientGroup.mk (s := A)) heq_p)
        have hv : i.val - α.length = j.val - α.length := congrArg Fin.val hfin
        exact Fin.ext (by omega)
    refine ⟨k + 1, by omega, ?_⟩
    rw [← hW_len]
    exact cayleyGraph_hasSimpleCycle_of_word hSymm hOne W (by rw [hW_len, pow_succ]; omega)
      hW_mem hW_prod hW_inj
  -- Case 5: General commutator lift W = (α ++ β) ++ (invWord α ++ invWord β) (length 2^(k+2))
  let L := 2 ^ k
  let W := (α ++ β) ++ (invWord α ++ invWord β)
  have hW_len : W.length = 2 ^ (k + 2) := by
    simp only [W, List.length_append, invWord_length, hα_len, hβ_len]
    rw [pow_add]; ring
  have hW_mem : ∀ g ∈ W, g ∈ S := by
    intro g hg
    simp only [W, List.mem_append] at hg
    rcases hg with (h | h) | (h | h)
    · exact hα_mem g h
    · exact hβ_mem g h
    · exact invWord_mem hSymm hα_mem g h
    · exact invWord_mem hSymm hβ_mem g h
  have hW_prod : W.prod = 1 := by
    simp only [W, List.prod_append, invWord_prod]
    rw [hA_comm α.prod hα_closed β.prod hβ_closed]
    group
  have hblock0 : ∀ t < L, prefixProd W t = prefixProd α t := by
    intro t ht
    rw [prefixProd_append_left (α ++ β) _ t (by simp [hα_len, hβ_len]; omega),
        prefixProd_append_left α β t (by omega)]
  have hblock1 : ∀ t < L, prefixProd W (L + t) = α.prod * prefixProd β t := by
    intro t ht
    rw [prefixProd_append_left (α ++ β) _ (L + t) (by simp [hα_len, hβ_len]; omega)]
    have : L + t = α.length + t := by omega
    rw [this, prefixProd_append_right α β t]
  have hblock2 : ∀ t < L, prefixProd W (2 * L + t) = β.prod * prefixProd α (L - t) := by
    intro t ht
    have h1 : 2 * L + t = (α ++ β).length + t := by simp [hα_len, hβ_len]; omega
    rw [h1, prefixProd_append_right (α ++ β) (invWord α ++ invWord β) t,
        prefixProd_append_left (invWord α) (invWord β) t (by rw [invWord_length]; omega),
        prefixProd_invWord α t, List.prod_append]
    rw [hA_comm α.prod hα_closed β.prod hβ_closed, mul_assoc, ← mul_assoc α.prod α.prod⁻¹,
        mul_inv_cancel, one_mul, hα_len]
  have hblock3 : ∀ t < L, prefixProd W (3 * L + t) = prefixProd β (L - t) := by
    intro t ht
    have h1 : 3 * L + t = (α ++ β).length + ((invWord α).length + t) := by
      simp [invWord_length, hα_len, hβ_len]; omega
    rw [h1, prefixProd_append_right (α ++ β) (invWord α ++ invWord β),
        prefixProd_append_right (invWord α) (invWord β) t,
        prefixProd_invWord β t, List.prod_append, invWord_prod]
    rw [hA_comm α.prod hα_closed β.prod hβ_closed, ← mul_assoc, mul_assoc β.prod α.prod α.prod⁻¹,
        mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel, one_mul, hβ_len]
  have hW_inj : Function.Injective (fun i : Fin W.length => prefixProd W i.val) := by
    intro i j hij
    dsimp only at hij
    have hW_4L : W.length = 4 * L := by rw [hW_len, pow_add]; ring
    have hi_lt : i.val < 4 * L := hW_4L ▸ i.isLt
    have hj_lt : j.val < 4 * L := hW_4L ▸ j.isLt
    let bi := i.val / L; let ti := i.val % L
    let bj := j.val / L; let tj := j.val % L
    have hLpos : 0 < L := by omega
    have hti : ti < L := Nat.mod_lt _ hLpos
    have htj : tj < L := Nat.mod_lt _ hLpos
    have hbi : bi < 4 := Nat.div_lt_of_lt_mul (by linarith)
    have hbj : bj < 4 := Nat.div_lt_of_lt_mul (by linarith)
    have hi_eq : i.val = bi * L + ti := by rw [mul_comm]; exact (Nat.div_add_mod i.val L).symm
    have hj_eq : j.val = bj * L + tj := by rw [mul_comm]; exact (Nat.div_add_mod j.val L).symm
    have hval : ∀ (blk t : ℕ), blk < 4 → t < L →
        (blk = 0 ∧ prefixProd W (blk * L + t) = prefixProd α t) ∨
        (blk = 1 ∧ prefixProd W (blk * L + t) = α.prod * prefixProd β t) ∨
        (blk = 2 ∧ prefixProd W (blk * L + t) = β.prod * prefixProd α (L - t)) ∨
        (blk = 3 ∧ prefixProd W (blk * L + t) = prefixProd β (L - t)) := by
      intro blk t hblk ht
      interval_cases blk
      · left; exact ⟨rfl, by simpa using hblock0 t ht⟩
      · right; left; exact ⟨rfl, by simpa using hblock1 t ht⟩
      · right; right; left; exact ⟨rfl, hblock2 t ht⟩
      · right; right; right; exact ⟨rfl, hblock3 t ht⟩
    have hab_ne_a : β.prod * α.prod ≠ α.prod := fun h => hb1 (mul_right_eq_self.mp h)
    have hab_ne_b : β.prod * α.prod ≠ β.prod := fun h => ha1 (mul_left_eq_self.mp h)
    have hab_ne_1 : β.prod * α.prod ≠ 1 := by rw [hA_comm β.prod hβ_closed α.prod hα_closed]; exact hab_inv
    have hmk := congrArg (QuotientGroup.mk (s := A)) hij
    rw [hi_eq, hj_eq] at hij hmk
    have eval_i := hval bi ti hbi hti
    have eval_j := hval bj tj hbj htj
    rcases eval_i with ⟨rfl, hvi⟩ | ⟨rfl, hvi⟩ | ⟨rfl, hvi⟩ | ⟨rfl, hvi⟩ <;>
    rcases eval_j with ⟨rfl, hvj⟩ | ⟨rfl, hvj⟩ | ⟨rfl, hvj⟩ | ⟨rfl, hvj⟩ <;>
    rw [hvi, hvj] at hij hmk
    · have hfin : (⟨ti, by omega⟩ : Fin α.length) = ⟨tj, by omega⟩ := hα_inj hmk
      exact Fin.ext (by have := congrArg Fin.val hfin; omega)
    · simp only [QuotientGroup.mk_mul, haA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, prefixProd_zero, prefixProd_zero, mul_one] at hij; exact absurd hij.symm ha1
      · rw [hti0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk.symm (hβ_ne1 tj (by omega) (Nat.pos_of_ne_zero htj0))
      · rw [htj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk (hα_ne1 ti (by omega) (Nat.pos_of_ne_zero hti0))
      · exact absurd hmk (hdisj' ti tj (by omega) (by omega) (Nat.pos_of_ne_zero hti0) (Nat.pos_of_ne_zero htj0))
    · simp only [QuotientGroup.mk_mul, hbA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, ← hα_len, prefixProd_length] at hij
        exact absurd hij.symm hab_ne_1
      · rw [hti0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk.symm (hα_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hα_len, prefixProd_length, haA] at hmk
        exact absurd hmk (hα_ne1 ti (by omega) (Nat.pos_of_ne_zero hti0))
      · have hfin : (⟨ti, by omega⟩ : Fin α.length) = ⟨L - tj, by omega⟩ := hα_inj hmk
        have hteq : ti = L - tj := congrArg Fin.val hfin
        rw [← hteq] at hij; exact absurd (mul_right_eq_self.mp hij.symm) hb1
    · by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, ← hβ_len, prefixProd_length] at hij
        exact absurd hij.symm hb1
      · rw [hti0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk.symm (hβ_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hβ_len, prefixProd_length, hbA] at hmk
        exact absurd hmk (hα_ne1 ti (by omega) (Nat.pos_of_ne_zero hti0))
      · exact absurd hmk (hdisj' ti (L - tj) (by omega) (by omega) (Nat.pos_of_ne_zero hti0) (by omega))
    · simp only [QuotientGroup.mk_mul, haA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, prefixProd_zero, prefixProd_zero, mul_one] at hij; exact absurd hij ha1
      · rw [hti0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk.symm (hα_ne1 tj (by omega) (Nat.pos_of_ne_zero htj0))
      · rw [htj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk (hβ_ne1 ti (by omega) (Nat.pos_of_ne_zero hti0))
      · exact absurd hmk.symm (hdisj' tj ti (by omega) (by omega) (Nat.pos_of_ne_zero htj0) (Nat.pos_of_ne_zero hti0))
    · have hfin : (⟨ti, by omega⟩ : Fin β.length) = ⟨tj, by omega⟩ :=
        hβ_inj (congrArg (QuotientGroup.mk (s := A)) (mul_left_cancel hij))
      exact Fin.ext (by have := congrArg Fin.val hfin; omega)
    · simp only [QuotientGroup.mk_mul, haA, hbA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, mul_one, ← hα_len, prefixProd_length] at hij
        exact absurd hij.symm hab_ne_a
      · rw [hti0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk.symm (hα_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hα_len, prefixProd_length, haA] at hmk
        exact absurd hmk (hβ_ne1 ti (by omega) (Nat.pos_of_ne_zero hti0))
      · exact absurd hmk.symm (hdisj' (L - tj) ti (by omega) (by omega) (by omega) (Nat.pos_of_ne_zero hti0))
    · simp only [QuotientGroup.mk_mul, haA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, mul_one, ← hβ_len, prefixProd_length] at hij
        exact absurd hij hab
      · rw [hti0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk.symm (hβ_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hβ_len, prefixProd_length, hbA] at hmk
        exact absurd hmk (hβ_ne1 ti (by omega) (Nat.pos_of_ne_zero hti0))
      · have hfin : (⟨ti, by omega⟩ : Fin β.length) = ⟨L - tj, by omega⟩ := hβ_inj hmk
        have hteq : ti = L - tj := congrArg Fin.val hfin
        rw [← hteq] at hij; exact absurd (mul_right_eq_self.mp hij) ha1
    · simp only [QuotientGroup.mk_mul, hbA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, ← hα_len, prefixProd_length] at hij
        exact absurd hij hab_ne_1
      · rw [hti0, Nat.sub_zero, ← hα_len, prefixProd_length, haA] at hmk
        exact absurd hmk.symm (hα_ne1 tj (by omega) (Nat.pos_of_ne_zero htj0))
      · rw [htj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk (hα_ne1 (L - ti) (by omega) (by omega))
      · have hfin : (⟨L - ti, by omega⟩ : Fin α.length) = ⟨tj, by omega⟩ := hα_inj hmk
        have hteq : L - ti = tj := congrArg Fin.val hfin
        rw [hteq] at hij; exact absurd (mul_right_eq_self.mp hij) hb1
    · simp only [QuotientGroup.mk_mul, haA, hbA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, mul_one, ← hα_len, prefixProd_length] at hij
        exact absurd hij hab_ne_a
      · rw [hti0, Nat.sub_zero, ← hα_len, prefixProd_length, haA] at hmk
        exact absurd hmk.symm (hβ_ne1 tj (by omega) (Nat.pos_of_ne_zero htj0))
      · rw [htj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk (hα_ne1 (L - ti) (by omega) (by omega))
      · exact absurd hmk (hdisj' (L - ti) tj (by omega) (by omega) (by omega) (Nat.pos_of_ne_zero htj0))
    · have heq_p := mul_left_cancel hij
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · exact Fin.ext (by omega)
      · rw [hti0, Nat.sub_zero, ← hα_len, prefixProd_length] at heq_p
        have hmk' := congrArg (QuotientGroup.mk (s := A)) heq_p.symm
        rw [haA] at hmk'
        exact absurd hmk' (hα_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hα_len, prefixProd_length] at heq_p
        have hmk' := congrArg (QuotientGroup.mk (s := A)) heq_p
        rw [haA] at hmk'
        exact absurd hmk' (hα_ne1 (L - ti) (by omega) (by omega))
      · have hfin : (⟨L - ti, by omega⟩ : Fin α.length) = ⟨L - tj, by omega⟩ :=
          hα_inj (congrArg (QuotientGroup.mk (s := A)) heq_p)
        exact Fin.ext (by have := congrArg Fin.val hfin; omega)
    · simp only [QuotientGroup.mk_mul, hbA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, ← hα_len, prefixProd_length, ← hβ_len, prefixProd_length] at hij
        exact absurd hij hab_ne_b
      · rw [hti0, Nat.sub_zero, ← hα_len, prefixProd_length, haA] at hmk
        exact absurd hmk.symm (hβ_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hβ_len, prefixProd_length, hbA] at hmk
        exact absurd hmk (hα_ne1 (L - ti) (by omega) (by omega))
      · exact absurd hmk (hdisj' (L - ti) (L - tj) (by omega) (by omega) (by omega) (by omega))
    · by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, ← hβ_len, prefixProd_length] at hij
        exact absurd hij hb1
      · rw [hti0, Nat.sub_zero, ← hβ_len, prefixProd_length, hbA] at hmk
        exact absurd hmk.symm (hα_ne1 tj (by omega) (Nat.pos_of_ne_zero htj0))
      · rw [htj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk (hβ_ne1 (L - ti) (by omega) (by omega))
      · exact absurd hmk.symm (hdisj' tj (L - ti) (by omega) (by omega) (Nat.pos_of_ne_zero htj0) (by omega))
    · simp only [QuotientGroup.mk_mul, haA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, prefixProd_zero, mul_one, ← hβ_len, prefixProd_length] at hij
        exact absurd hij.symm hab
      · rw [hti0, Nat.sub_zero, ← hβ_len, prefixProd_length, hbA] at hmk
        exact absurd hmk.symm (hβ_ne1 tj (by omega) (Nat.pos_of_ne_zero htj0))
      · rw [htj0, prefixProd_zero, QuotientGroup.mk_one] at hmk
        exact absurd hmk (hβ_ne1 (L - ti) (by omega) (by omega))
      · have hfin : (⟨L - ti, by omega⟩ : Fin β.length) = ⟨tj, by omega⟩ := hβ_inj hmk
        have hteq : L - ti = tj := congrArg Fin.val hfin
        rw [hteq] at hij; exact absurd (mul_right_eq_self.mp hij.symm) ha1
    · simp only [QuotientGroup.mk_mul, hbA, one_mul] at hmk
      by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · rw [hti0, htj0, Nat.sub_zero, ← hα_len, prefixProd_length, ← hβ_len, prefixProd_length] at hij
        exact absurd hij.symm hab_ne_b
      · rw [hti0, Nat.sub_zero, ← hβ_len, prefixProd_length, hbA] at hmk
        exact absurd hmk.symm (hα_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hα_len, prefixProd_length, haA] at hmk
        exact absurd hmk (hβ_ne1 (L - ti) (by omega) (by omega))
      · exact absurd hmk.symm (hdisj' (L - tj) (L - ti) (by omega) (by omega) (by omega) (by omega))
    · by_cases hti0 : ti = 0 <;> by_cases htj0 : tj = 0
      · exact Fin.ext (by omega)
      · rw [hti0, Nat.sub_zero, ← hβ_len, prefixProd_length] at hij
        have hmk' := congrArg (QuotientGroup.mk (s := A)) hij.symm
        rw [hbA] at hmk'
        exact absurd hmk' (hβ_ne1 (L - tj) (by omega) (by omega))
      · rw [htj0, Nat.sub_zero, ← hβ_len, prefixProd_length] at hij
        have hmk' := congrArg (QuotientGroup.mk (s := A)) hij
        rw [hbA] at hmk'
        exact absurd hmk' (hβ_ne1 (L - ti) (by omega) (by omega))
      · have hfin : (⟨L - ti, by omega⟩ : Fin β.length) = ⟨L - tj, by omega⟩ := hβ_inj hmk
        exact Fin.ext (by have := congrArg Fin.val hfin; omega)
  refine ⟨k + 2, by omega, ?_⟩
  rw [← hW_len]
  have hlen3 : 3 ≤ W.length := by rw [hW_len, pow_add]; omega
  exact cayleyGraph_hasSimpleCycle_of_word hSymm hOne W hlen3 hW_mem hW_prod hW_inj

end AbelianFigureEightLift

/-! ## Section 5: Universal Metabelian Commutator Cycles & Type I Girth ≥ 7 Closure -/

section MetabelianCommutatorCycles

/-- A group `G` is metabelian if it has an abelian normal subgroup `A ◁ G` containing all
commutators `g * h * g⁻¹ * h⁻¹` (equivalently `G'' = 1`). -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, A.Normal ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
    (∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ A)

/-- **Universal Type I Metabelian Length-16 Identity**:
In EVERY metabelian group `G` with three involutions `a^2 = b^2 = c^2 = 1`,
`w_I(a, b, c) = a b a b c a b c b a b a c b a c = [(ab)^2, c a b c] = 1`. -/
theorem metabelian_type1_wI_eq_one {G : Type*} [Group G] (hM : IsMetabelian G)
    {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    ([a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c] : List G).prod = 1 := by
  rcases hM with ⟨A, _, hA_comm, hcomm_mem⟩
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hab2_mem : a * b * a * b ∈ A := by
    have h1 := hcomm_mem a b
    rwa [ha_inv, hb_inv] at h1
  have hcab_mem : c * (a * b) * c * (b * a) ∈ A := by
    have h1 := hcomm_mem c (a * b)
    have hab_inv : (a * b)⁻¹ = b * a := by rw [mul_inv_rev, ha_inv, hb_inv]
    rwa [hc_inv, hab_inv] at h1
  have hcomm := hA_comm _ hab2_mem _ hcab_mem
  have hcomm_cabc : (a * b * a * b) * (c * a * b * c) = (c * a * b * c) * (a * b * a * b) := by
    have hcabc_eq : c * a * b * c = (c * (a * b) * c * (b * a)) * (a * b) := by
      simp only [mul_assoc]
      rw [← mul_assoc a a, ha, one_mul, ← mul_assoc b b, hb, one_mul]
    rw [hcabc_eq, ← mul_assoc, hcomm, mul_assoc]
    congr 1
    simp only [mul_assoc]
  have hinv_ab2 : (a * b * a * b) * (b * a * b * a) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc b b, hb, one_mul, ← mul_assoc a a, ha, one_mul,
        ← mul_assoc b b, hb, one_mul, ha]
  have hinv_cabc : (c * a * b * c) * (c * b * a * c) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc c c, hc, one_mul, ← mul_assoc b b, hb, one_mul,
        ← mul_assoc a a, ha, one_mul, hc]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  calc a * (b * (a * (b * (c * (a * (b * (c * (b * (a * (b * (a * (c * (b * (a * c))))))))))))))
      = ((a * b * a * b) * (c * a * b * c)) * ((b * a * b * a) * (c * b * a * c)) := by
        simp only [mul_assoc]
    _ = ((c * a * b * c) * (a * b * a * b)) * ((b * a * b * a) * (c * b * a * c)) := by
        rw [hcomm_cabc]
    _ = (c * a * b * c) * (((a * b * a * b) * (b * a * b * a)) * (c * b * a * c)) := by
        simp only [mul_assoc]
    _ = (c * a * b * c) * (c * b * a * c) := by rw [hinv_ab2, one_mul]
    _ = 1 := hinv_cabc

/-- **Universal Non-Metabelian Length-16 Identity under `(abc)^2 = 1`**:
In EVERY group `G` (NOT even metabelian or solvable!) with `a^2 = b^2 = c^2 = 1` and
`(a * b * c)^2 = 1`, the non-backtracking length-16 word `abababcacababcbc` equals `1`. -/
theorem non_metabelian_abc2_universal_16_walk {G : Type*} [Group G]
    {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (habc2 : a * b * c * a * b * c = 1) :
    ([a, b, a, b, a, b, c, a, c, a, b, a, b, c, b, c] : List G).prod = 1 := by
  have hcabc : c * a * b * c = b * a := by
    have h1 : (b * a) * (a * b * c * a * b * c) = b * a := by rw [habc2, mul_one]
    have h2 : (b * a) * (a * b * c * a * b * c) = c * a * b * c := by
      simp only [mul_assoc]
      rw [← mul_assoc a a, ha, one_mul, ← mul_assoc b b, hb, one_mul]
    exact h2.symm.trans h1
  have hcab2c : c * a * b * a * b * c = b * a * b * a := by
    calc c * a * b * a * b * c
        = c * a * b * (c * c) * a * b * c := by rw [hc, mul_one]
      _ = (c * a * b * c) * (c * a * b * c) := by simp only [mul_assoc]
      _ = (b * a) * (b * a) := by rw [hcabc]
      _ = b * a * b * a := by simp only [mul_assoc]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  calc a * (b * (a * (b * (a * (b * (c * (a * (c * (a * (b * (a * (b * (c * (b * c))))))))))))))
      = (a * b * a * b * a * b) * (c * a * (c * a * b * a * b * c) * b * c) := by
        simp only [mul_assoc]
    _ = (a * b * a * b * a * b) * (c * a * (b * a * b * a) * b * c) := by rw [hcab2c]
    _ = (a * b * a * b * a * b) * (c * a * b * a * b * a * b * c) := by simp only [mul_assoc]
    _ = (a * b * a * b * a * b) * ((c * a * b * c) * (c * a * b * c) * (c * a * b * c)) := by
        have h3 : c * a * b * a * b * a * b * c =
            (c * a * b * c) * (c * a * b * c) * (c * a * b * c) := by
          simp only [mul_assoc]
          rw [← mul_assoc c c, hc, one_mul]
          calc c * (a * (b * (a * (b * (a * (b * c))))))
              = c * (a * (b * (a * (b * (c * (c * (a * (b * c)))))))) := by
                rw [← mul_assoc c c, hc, one_mul]
            _ = _ := by simp only [mul_assoc]
        rw [h3]
    _ = (a * b * a * b * a * b) * ((b * a) * (b * a) * (b * a)) := by rw [hcabc]
    _ = 1 := by
        simp only [mul_assoc]
        rw [← mul_assoc b b, hb, one_mul, ← mul_assoc a a, ha, one_mul,
            ← mul_assoc b b, hb, one_mul, ← mul_assoc a a, ha, one_mul,
            ← mul_assoc b b, hb, one_mul, ha]

/-- **Universal Degree-≥4 Metabelian Length-16 Identity**:
In EVERY metabelian group `G`, `w_4(s, t) = [s t s⁻¹ t⁻¹, s⁻¹ t⁻¹ s t] = 1`. -/
theorem metabelian_deg4_w4_eq_one {G : Type*} [Group G] (hM : IsMetabelian G) (s t : G) :
    ([s, t, s⁻¹, t⁻¹, s⁻¹, t⁻¹, s, t, t, s, t⁻¹, s⁻¹, t⁻¹, s⁻¹, t, s] : List G).prod = 1 := by
  rcases hM with ⟨A, _, hA_comm, hcomm_mem⟩
  have h1 : s * t * s⁻¹ * t⁻¹ ∈ A := hcomm_mem s t
  have h2 : s⁻¹ * t⁻¹ * s * t ∈ A := by
    have := hcomm_mem s⁻¹ t⁻¹
    simpa only [inv_inv] using this
  have hcomm := hA_comm _ h1 _ h2
  simp only [List.prod_cons, List.prod_nil, mul_one]
  calc s * (t * (s⁻¹ * (t⁻¹ * (s⁻¹ * (t⁻¹ * (s * (t * (t * (s * (t⁻¹ * (s⁻¹ * (t⁻¹ * (s⁻¹ * (t * s))))))))))))))
      = ((s * t * s⁻¹ * t⁻¹) * (s⁻¹ * t⁻¹ * s * t)) *
        ((t * s * t⁻¹ * s⁻¹) * (t⁻¹ * s⁻¹ * t * s)) := by simp only [mul_assoc]
    _ = ((s⁻¹ * t⁻¹ * s * t) * (s * t * s⁻¹ * t⁻¹)) *
        ((t * s * t⁻¹ * s⁻¹) * (t⁻¹ * s⁻¹ * t * s)) := by rw [hcomm]
    _ = 1 := by group

/-- **Universal Type II Cubic Metabelian Length-32 Identity**:
In EVERY metabelian group `G` with `a^2 = 1`,
`w_II(a, s) = [s [a, s^2] s⁻¹, s⁻³ [a, s^2] s³] = 1` (length 32 = 2^5). -/
theorem metabelian_type2_wII_eq_one {G : Type*} [Group G] (hM : IsMetabelian G)
    {a s : G} (ha : a * a = 1) :
    ([s, a, s, s, a, s⁻¹, s⁻¹, s⁻¹,
      s⁻¹, s⁻¹, s⁻¹, a, s, s, a, s,
      s, s, s, a, s⁻¹, s⁻¹, a, s⁻¹,
      s⁻¹, a, s⁻¹, s⁻¹, a, s, s, s] : List G).prod = 1 := by
  rcases hM with ⟨A, hA_norm, hA_comm, hcomm_mem⟩
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hc_mem : a * (s * s) * a * (s⁻¹ * s⁻¹) ∈ A := by
    have h1 := hcomm_mem a (s * s)
    have hs2_inv : (s * s)⁻¹ = s⁻¹ * s⁻¹ := mul_inv_rev s s
    rwa [ha_inv, hs2_inv] at h1
  let c := a * (s * s) * a * (s⁻¹ * s⁻¹)
  let x := s * c * s⁻¹
  let y := (s⁻¹ * s⁻¹ * s⁻¹) * c * (s * s * s)
  have hx_mem : x ∈ A := hA_norm.conj_mem c hc_mem s
  have hy_mem : y ∈ A := by
    have hinv : (s⁻¹ * s⁻¹ * s⁻¹)⁻¹ = s * s * s := by group
    simpa only [y, hinv] using hA_norm.conj_mem c hc_mem (s⁻¹ * s⁻¹ * s⁻¹)
  have hcomm := hA_comm x hx_mem y hy_mem
  have hx_eq : x = s * a * s * s * a * s⁻¹ * s⁻¹ * s⁻¹ := by simp [x, c, mul_assoc]
  have hy_eq : y = s⁻¹ * s⁻¹ * s⁻¹ * a * s * s * a * s := by
    simp only [y, c, mul_assoc]
    group
  have hxi_eq : x⁻¹ = s * s * s * a * s⁻¹ * s⁻¹ * a * s⁻¹ := by
    rw [hx_eq]; simp only [mul_inv_rev, inv_inv, ha_inv, mul_assoc]
  have hyi_eq : y⁻¹ = s⁻¹ * a * s⁻¹ * s⁻¹ * a * s * s * s := by
    rw [hy_eq]; simp only [mul_inv_rev, inv_inv, ha_inv, mul_assoc]
  have hcomm_prod : x * y * x⁻¹ * y⁻¹ = 1 := by
    rw [hcomm]; group
  have hlist : ([s, a, s, s, a, s⁻¹, s⁻¹, s⁻¹,
      s⁻¹, s⁻¹, s⁻¹, a, s, s, a, s,
      s, s, s, a, s⁻¹, s⁻¹, a, s⁻¹,
      s⁻¹, a, s⁻¹, s⁻¹, a, s, s, s] : List G).prod = x * y * x⁻¹ * y⁻¹ := by
    rw [hx_eq, hy_eq, hxi_eq, hyi_eq]
    simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  exact hlist.trans hcomm_prod

/-- **MAIN THEOREM 4 (Unconditional Unbounded-n Closure of Type I Cubic Metabelian Cayley Graphs
with `G/G' ≅ (ℤ/2ℤ)^3` and Girth ≥ 7)**:
Suppose `G` is metabelian, `a, b, c ∈ G` are involutions mapping to the standard basis of
`(ℤ/2ℤ)^3` via a homomorphism `φ : G →* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`, and
`Cay(G, {a, b, c})` has girth ≥ 7 (no non-backtracking closed walk of length ≤ 6). Then
`Cay(G, {a, b, c})` UNCONDITIONALLY contains a simple cycle of length 8 or 16! -/
theorem metabelian_type1_girth7_has_pow2_cycle {G : Type*} [Group G]
    (hM : IsMetabelian G) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hSymm : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ ∈ ({a, b, c} : Set G))
    (hOne : (1 : G) ∉ ({a, b, c} : Set G))
    (φ : G →* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))
    (hφa : φ a = Multiplicative.ofAdd (1, 0, 0))
    (hφb : φ b = Multiplicative.ofAdd (0, 1, 0))
    (hφc : φ c = Multiplicative.ofAdd (0, 0, 1))
    (hgirth7 : ∀ (u : List G), 1 ≤ u.length → u.length ≤ 6 →
      (∀ g ∈ u, g ∈ ({a, b, c} : Set G)) →
      (∀ idx : ℕ, (hidx : idx + 1 < u.length) → u[idx] ≠ u[idx + 1]) →
      u.prod ≠ 1) :
    HasPow2Cycle (cayleyGraph G {a, b, c} hSymm hOne) := by
  let w : List G := [a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c]
  have hw_len : w.length = 16 := rfl
  have hw_mem : ∀ g ∈ w, g ∈ ({a, b, c} : Set G) := by
    intro g hg; simp [w] at hg; rcases hg with rfl | rfl | rfl <;> simp
  have hw_prod : w.prod = 1 := metabelian_type1_wI_eq_one hM ha hb hc
  have hab_ne : a ≠ b := by intro h; have := congrArg φ h; rw [hφa, hφb] at this; exact absurd this (by decide)
  have hbc_ne : b ≠ c := by intro h; have := congrArg φ h; rw [hφb, hφc] at this; exact absurd this (by decide)
  have hac_ne : a ≠ c := by intro h; have := congrArg φ h; rw [hφa, hφc] at this; exact absurd this (by decide)
  have hw_nb : ∀ (i j : ℕ), i < j → j ≤ 16 →
      ∀ idx : ℕ, (hidx : idx + 1 < ((w.drop i).take (j - i)).length) →
      ((w.drop i).take (j - i))[idx] ≠ ((w.drop i).take (j - i))[idx + 1] := by
    intro i j hij hj16 idx hidx
    have hidx' : i + idx + 1 < 16 := by
      have hlen : ((w.drop i).take (j - i)).length = j - i := by
        rw [List.length_take, List.length_drop, hw_len]; omega
      omega
    simp only [List.getElem_take, List.getElem_drop]
    have h1 : i + idx < 15 := by omega
    have hstep : ∀ k : Fin 15, w[k.val] ≠ w[k.val + 1] := by
      intro k
      fin_cases k <;> simp [w, hab_ne, hbc_ne, hac_ne, hab_ne.symm, hbc_ne.symm, hac_ne.symm]
    exact hstep ⟨i + idx, h1⟩
  by_cases hinj : Function.Injective (fun i : Fin w.length => prefixProd w i.val)
  · refine ⟨4, by omega, ?_⟩
    have h16 : (2 : ℕ) ^ 4 = w.length := by norm_num [hw_len]
    rw [h16]
    exact cayleyGraph_hasSimpleCycle_of_word hSymm hOne w (by omega) hw_mem hw_prod hinj
  · have hex : ∃ i j : Fin 16, i.val < j.val ∧ prefixProd w i.val = prefixProd w j.val := by
      rw [Function.Injective] at hinj
      push_neg at hinj
      rcases hinj with ⟨i, j, hij, hne⟩
      have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact ⟨⟨i.val, i.isLt⟩, ⟨j.val, j.isLt⟩, hlt, hij⟩
      · exact ⟨⟨j.val, j.isLt⟩, ⟨i.val, i.isLt⟩, hgt, hij.symm⟩
    rcases hex with ⟨i, j, hij, heq⟩
    let u := (w.drop i.val).take (j.val - i.val)
    have hu_len : u.length = j.val - i.val := by
      simp [u, List.length_take, List.length_drop, hw_len]; omega
    have hu_prod : u.prod = 1 := by
      have hsplit : w.take j.val = w.take i.val ++ u := by
        have : j.val = i.val + (j.val - i.val) := by omega
        conv_lhs => rw [this, List.take_add]
      have hmul : prefixProd w i.val * u.prod = prefixProd w j.val := by
        simp only [prefixProd, hsplit, List.prod_append]
      rw [← heq] at hmul
      exact mul_left_cancel (a := prefixProd w i.val) (by rw [hmul, mul_one])
    have hu_mem : ∀ g ∈ u, g ∈ ({a, b, c} : Set G) := fun g hg =>
      hw_mem g (List.mem_of_mem_drop (List.mem_of_mem_take hg))
    let u' := w.drop j.val ++ w.take i.val
    have hu'_len : u'.length = 16 - (j.val - i.val) := by
      simp [u', List.length_append, List.length_drop, List.length_take, hw_len]; omega
    have hu'_prod : u'.prod = 1 := by
      have hdecomp : w = w.take i.val ++ u ++ w.drop j.val := by
        have h1 : w.take j.val ++ w.drop j.val = w := List.take_append_drop j.val w
        have h2 : w.take j.val = w.take i.val ++ u := by
          have : j.val = i.val + (j.val - i.val) := by omega
          conv_lhs => rw [this, List.take_add]
        rw [← h2, h1]
      have h1 : prefixProd w i.val * u.prod * (w.drop j.val).prod = 1 := by
        calc prefixProd w i.val * u.prod * (w.drop j.val).prod
            = (w.take i.val ++ u ++ w.drop j.val).prod := by simp [prefixProd, List.prod_append]
          _ = w.prod := by rw [← hdecomp]
          _ = 1 := hw_prod
      rw [hu_prod, mul_one] at h1
      have h2 : (w.drop j.val).prod * (w.take i.val).prod = 1 := by
        have hinv : (w.drop j.val).prod = (prefixProd w i.val)⁻¹ :=
          eq_inv_of_mul_eq_one_right h1
        rw [hinv]; exact inv_mul_cancel _
      simpa [u', List.prod_append] using h2
    have hu'_mem : ∀ g ∈ u', g ∈ ({a, b, c} : Set G) := by
      intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hw_mem g (List.mem_of_mem_drop h)
      · exact hw_mem g (List.mem_of_mem_take h)
    have hu_gt6 : 6 < j.val - i.val := by
      by_contra hle
      exact hgirth7 u (by omega) (by omega) hu_mem (hw_nb i.val j.val hij (by omega)) hu_prod
    have hu'_gt6 : 6 < 16 - (j.val - i.val) := by
      by_contra hle
      apply hgirth7 u' (by omega) (by omega) hu'_mem _ hu'_prod
      intro idx hidx
      have h15_0 : w[15] ≠ w[0] := by simp [w, hac_ne.symm]
      have hstep : ∀ k : Fin 15, w[k.val] ≠ w[k.val + 1] := by
        intro k
        fin_cases k <;> simp [w, hab_ne, hbc_ne, hac_ne, hab_ne.symm, hbc_ne.symm, hac_ne.symm]
      have hdl : (w.drop j.val).length = 16 - j.val := by simp [hw_len]
      by_cases h1 : idx + 1 < (w.drop j.val).length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        simp only [List.getElem_drop]
        exact hstep ⟨j.val + idx, by omega⟩
      · by_cases h2 : idx < (w.drop j.val).length
        · rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
          simp only [List.getElem_drop, List.getElem_take]
          have h15 : j.val + idx = 15 := by omega
          have h0 : idx + 1 - (w.drop j.val).length = 0 := by omega
          simp only [h15, h0]
          exact h15_0
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [List.getElem_take]
          have hk_lt : idx - (w.drop j.val).length < 15 := by omega
          have hsucc : idx + 1 - (w.drop j.val).length = (idx - (w.drop j.val).length) + 1 := by omega
          rw [hsucc]
          exact hstep ⟨idx - (w.drop j.val).length, hk_lt⟩
    have hφ_u : φ u.prod = 1 := by rw [hu_prod, map_one]
    have h_len8 : j.val - i.val = 8 := by
      have hcases : j.val - i.val = 7 ∨ j.val - i.val = 8 ∨ j.val - i.val = 9 := by omega
      rcases hcases with h7 | h8 | h9
      · exfalso
        have : j.val = i.val + 7 := by omega
        fin_cases i <;> fin_cases j <;> simp only [Fin.val_mk] at this <;> try omega
        all_goals
          simp only [u, w, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
            List.prod_cons, List.prod_nil, mul_one, map_mul, hφa, hφb, hφc,
            ← ofAdd_add] at hφ_u
          exact absurd hφ_u (by decide)
      · exact h8
      · exfalso
        have : j.val = i.val + 9 := by omega
        fin_cases i <;> fin_cases j <;> simp only [Fin.val_mk] at this <;> try omega
        all_goals
          simp only [u, w, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
            List.prod_cons, List.prod_nil, mul_one, map_mul, hφa, hφb, hφc,
            ← ofAdd_add] at hφ_u
          exact absurd hφ_u (by decide)
    have hu_inj : Function.Injective (fun p : Fin u.length => prefixProd u p.val) := by
      intro p q hpq
      by_contra hne
      wlog hlt : p.val < q.val generalizing p q
      · exact this q p hpq.symm (Ne.symm hne) (by omega)
      let sub := (u.drop p.val).take (q.val - p.val)
      have hsub_len : sub.length = q.val - p.val := by
        simp [sub, List.length_take, List.length_drop]; omega
      have hsub_prod : sub.prod = 1 := by
        have hsplit : u.take q.val = u.take p.val ++ sub := by
          have : q.val = p.val + (q.val - p.val) := by omega
          conv_lhs => rw [this, List.take_add]
        have hmul : prefixProd u p.val * sub.prod = prefixProd u q.val := by
          simp only [prefixProd, hsplit, List.prod_append]
        rw [← hpq] at hmul
        exact mul_left_cancel (a := prefixProd u p.val) (by rw [hmul, mul_one])
      have hsub_mem : ∀ g ∈ sub, g ∈ ({a, b, c} : Set G) := fun g hg =>
        hu_mem g (List.mem_of_mem_drop (List.mem_of_mem_take hg))
      have hsub_nb : ∀ idx : ℕ, (hidx : idx + 1 < sub.length) → sub[idx] ≠ sub[idx + 1] := by
        intro idx hidx
        simp only [sub, List.getElem_take, List.getElem_drop]
        exact hw_nb i.val j.val hij (by omega) (p.val + idx) (by omega)
      by_cases hle6 : q.val - p.val ≤ 6
      · exact hgirth7 sub (by omega) (by omega) hsub_mem hsub_nb hsub_prod
      · have hqp7 : q.val - p.val = 7 := by omega
        have hp0 : p.val = 0 := by omega
        have hlast : u[7]'(by omega) = 1 := by
          have hs := prefixProd_succ u 7 (by omega)
          rw [show (7 + 1) = u.length by omega, prefixProd_length, hu_prod] at hs
          have hsub_eq : sub = u.take 7 := by simp [sub, hp0, hqp7]
          have hp7 : prefixProd u 7 = 1 := by simpa [prefixProd, ← hsub_eq] using hsub_prod
          rw [hp7, one_mul] at hs
          exact hs.symm
        exact hOne (hlast ▸ hu_mem _ (List.getElem_mem (by omega)))
    refine ⟨3, by omega, ?_⟩
    have h8 : (2 : ℕ) ^ 3 = u.length := by omega
    rw [h8]
    exact cayleyGraph_hasSimpleCycle_of_word hSymm hOne u (by omega) hu_mem hu_prod hu_inj

end MetabelianCommutatorCycles

end E64Wave9Agent5
