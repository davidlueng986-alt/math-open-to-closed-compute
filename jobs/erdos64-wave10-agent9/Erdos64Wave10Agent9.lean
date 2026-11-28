import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 10 Agent 9

Complete, unconditional, **girth-free** and **all-order (finite and infinite groups)**
formalization in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorryAx`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

## Main Results
1. **Word-to-Simple-Cycle Engine** (`simpleCycle_of_word`, `word_len8_has_c4_or_c8`,
   `word_len16_has_c4_or_c8_or_c16`): exact subword-collision criteria for `C₄`, `C₈`, `C₁₆`.
2. **Complete Girth-Free Type-0 Metabelian Closure** (`metabelian_type0_erdos_gyarfas`):
   For ANY metabelian group `G` (finite or infinite, arbitrary girth) and ANY symmetric
   `S ⊆ G \ {1}` containing two distinct non-inverse non-involutions `a, b ∈ S`,
   `Cay(G, S)` contains a simple cycle of length `4`, `8`, or `16`.
   - Corollary (`odd_order_metabelian_erdos_gyarfas`): every involution-free metabelian
     Cayley graph with `|S| ≥ 3` (including every odd-order metabelian group) has `C₄`, `C₈`, or `C₁₆`.
3. **Complete Girth-Free Type-II (3-Involution) Metabelian Closure**
   (`metabelian_three_involution_erdos_gyarfas`):
   For ANY metabelian group `G` (finite or infinite, arbitrary girth) and ANY symmetric
   `S ⊆ G \ {1}` containing three distinct involutions `a, b, c ∈ S`,
   `Cay(G, S)` contains a simple cycle of length `4`, `8`, or `16`.
   - Includes a standalone Generalized Dihedral 3-involution closure (`gendih_three_involution_erdos_gyarfas`)
     requiring only `a * b * c = c * b * a` (no metabelian hypothesis).
4. **Unified Degree-≥-5 Metabelian Closure** (`metabelian_deg_ge_5_erdos_gyarfas`):
   Every metabelian Cayley graph (finite or infinite, arbitrary girth) with a 5-element
   subset of `S` contains a simple cycle of length `4`, `8`, or `16`.
-/

namespace E64Wave10Agent9

open SimpleGraph

/-! ### 1. Core Definitions -/

/-- A simple cycle of length `L ≥ 3` in a simple graph `G`. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) where
  hL : 3 ≤ L
  verts : Fin L → V
  inj : Function.Injective verts
  adj : ∀ i : Fin L, G.Adj (verts i) (verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- Erdős–Gyárfás property: existence of a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ Nonempty (SimpleCycle G (2 ^ k))

/-- Strong bounded-scale Erdős–Gyárfás property: existence of `C₄`, `C₈`, or `C₁₆`. -/
def HasPow2CycleLe16 {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (SimpleCycle G 4) ∨ Nonempty (SimpleCycle G 8) ∨ Nonempty (SimpleCycle G 16)

/-- Theorem 1: `HasPow2CycleLe16` implies `HasPow2Cycle`. -/
theorem HasPow2CycleLe16.toHasPow2Cycle {V : Type*} {G : SimpleGraph V}
    (h : HasPow2CycleLe16 G) : HasPow2Cycle G := by
  rcases h with h4 | h8 | h16
  · exact ⟨2, le_rfl, h4⟩
  · exact ⟨3, by norm_num, h8⟩
  · exact ⟨4, by norm_num, h16⟩

/-- Undirected Cayley graph `Cay(G, S)` for a symmetric generating set `S` not containing `1`. -/
def CayleyGraph (G : Type*) [Group G] (S : Set G)
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph G where
  Adj x y := ∃ s ∈ S, y = x * s
  symm := ⟨fun x y => by
    rintro ⟨s, hs, rfl⟩
    exact ⟨s⁻¹, hsym s hs, by simp⟩⟩
  loopless := ⟨fun x => by
    rintro ⟨s, hs, h⟩
    have hs1 : s = 1 := by
      have := congrArg (x⁻¹ * ·) h
      simpa using this.symm
    exact h1 (hs1 ▸ hs)⟩

/-! ### 2. Derived Subgroup and Metabelian Infrastructure -/

/-- The derived (commutator) subgroup `[G, G]`. -/
def derivedSubgroup (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure { z : G | ∃ a b : G, z = a * b * a⁻¹ * b⁻¹ }

/-- Theorem 2: The derived subgroup `[G, G]` is normal in `G`. -/
instance derivedSubgroup_normal (G : Type*) [Group G] : (derivedSubgroup G).Normal where
  conj_mem x hx g := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, b, rfl⟩
      apply Subgroup.subset_closure
      refine ⟨g * a * g⁻¹, g * b * g⁻¹, ?_⟩
      group
    | one => simp
    | mul y z _ _ ihy ihz =>
      have : g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) := by group
      rw [this]
      exact (derivedSubgroup G).mul_mem ihy ihz
    | inv y _ ihy =>
      have : g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ := by group
      rw [this]
      exact (derivedSubgroup G).inv_mem ihy

/-- A group `G` is metabelian if its derived subgroup `[G, G]` is abelian. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ x ∈ derivedSubgroup G, ∀ y ∈ derivedSubgroup G, x * y = y * x

lemma mem_derivedSubgroup_comm {G : Type*} [Group G] (a b : G) :
    a * b * a⁻¹ * b⁻¹ ∈ derivedSubgroup G :=
  Subgroup.subset_closure ⟨a, b, rfl⟩

/-- Theorem 3: The abelianization `G ⧸ [G, G]` is commutative. -/
theorem quotDerived_mul_comm {G : Type*} [Group G] (x y : G ⧸ derivedSubgroup G) :
    x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      change ((a * b : G) : G ⧸ derivedSubgroup G) = ((b * a : G) : G ⧸ derivedSubgroup G)
      rw [QuotientGroup.eq]
      have hcomm : b⁻¹ * a⁻¹ * b * a ∈ derivedSubgroup G := by
        simpa using mem_derivedSubgroup_comm b⁻¹ a⁻¹
      have heq : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b * a := by group
      rw [heq]
      exact hcomm

local instance quotDerived_commGroup (G : Type*) [Group G] :
    CommGroup (G ⧸ derivedSubgroup G) where
  mul_comm := quotDerived_mul_comm

lemma mem_derived_of_quot_eq_one {G : Type*} [Group G] {x : G}
    (h : (x : G ⧸ derivedSubgroup G) = 1) : x ∈ derivedSubgroup G :=
  (QuotientGroup.eq_one_iff x).mp h

/-! ### 3. General Word-to-Simple-Cycle Engine -/

/-- Prefix product of a cyclic word `w : Fin L → G` (`L > 0`). -/
def wordPrefix {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) : ℕ → G
  | 0 => 1
  | n + 1 => wordPrefix hL w n * w ⟨n % L, Nat.mod_lt n hL⟩

/-- Contiguous cyclic subword product starting at index `i` of length `d`. -/
def subwordProd {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i d : ℕ) : G :=
  (wordPrefix hL w i)⁻¹ * wordPrefix hL w (i + d)

private lemma wordPrefix_succ {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (n : ℕ) :
    wordPrefix hL w (n + 1) = wordPrefix hL w n * w ⟨n % L, Nat.mod_lt n hL⟩ := rfl

private lemma wordPrefix_add_L {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G)
    (hw1 : wordPrefix hL w L = 1) (n : ℕ) :
    wordPrefix hL w (L + n) = wordPrefix hL w n := by
  induction n with
  | zero => simpa [wordPrefix] using hw1
  | succ n ih =>
    have hadd : L + (n + 1) = (L + n) + 1 := by omega
    rw [hadd, wordPrefix_succ, wordPrefix_succ, ih]
    have hmod : (L + n) % L = n % L := by simp
    simp [hmod]

private lemma subwordProd_zero {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i : ℕ) :
    subwordProd hL w i 0 = 1 := by
  simp [subwordProd]

private lemma subwordProd_succ {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i d : ℕ) :
    subwordProd hL w i (d + 1) = subwordProd hL w i d * w ⟨(i + d) % L, Nat.mod_lt _ hL⟩ := by
  simp only [subwordProd, show i + (d + 1) = (i + d) + 1 by omega, wordPrefix_succ, mul_assoc]

private lemma subwordProd_shift_eq {G : Type*} [Group G] {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    (w : Fin L → G) (i0 : ℕ) (k d : ℕ) (hkm : k + d ≤ m) :
    let u : Fin m → G := fun t => w ⟨(i0 + t.val) % L, Nat.mod_lt _ hL⟩
    subwordProd hm u k d = subwordProd hL w ((i0 + k) % L) d := by
  intro u
  induction d with
  | zero => simp [subwordProd_zero]
  | succ d ih =>
    rw [subwordProd_succ, subwordProd_succ, ih (by omega)]
    have hkd : k + d < m := by omega
    have hmod1 : (k + d) % m = k + d := Nat.mod_eq_of_lt hkd
    have hmod2 : ((i0 + k) % L + d) % L = (i0 + (k + d)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    simp only [u, hmod1, hmod2]

private lemma subwordProd_wrap_eq_one_iff {G : Type*} [Group G] {m : ℕ} (hm : 0 < m)
    (u : Fin m → G) (hu1 : wordPrefix hm u m = 1) (k d : ℕ) (_hk : k < m) (hd : d ≤ m) (hgt : m < k + d) :
    subwordProd hm u k d = 1 → subwordProd hm u (k + d - m) (m - d) = 1 := by
  intro h
  have hkd : k + d = m + (k + d - m) := by omega
  have hkr : (k + d - m) + (m - d) = k := by omega
  rw [subwordProd, hkd, wordPrefix_add_L hm u hu1] at h
  have hinv : (wordPrefix hm u (k + d - m))⁻¹ * wordPrefix hm u k = 1 := by
    have := congrArg (·⁻¹) h
    simpa [mul_inv_rev] using this
  simpa only [subwordProd, hkr] using hinv

/-- Theorem 4 (Word-to-Simple-Cycle Engine):
A closed word `w : Fin L → G` (`L ≥ 3`) with steps in `S` and no nonempty cyclic subword
of length `≤ L / 2` equal to `1` yields a simple `L`-cycle in `Cay(G, S)`. -/
theorem simpleCycle_of_word {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {L : ℕ} (hL : 3 ≤ L) (w : Fin L → G)
    (hwS : ∀ i : Fin L, w i ∈ S)
    (hw1 : wordPrefix (by omega : 0 < L) w L = 1)
    (hno : ∀ i : Fin L, ∀ d : ℕ, 1 ≤ d → d ≤ L / 2 → subwordProd (by omega : 0 < L) w i.val d ≠ 1) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) L) := by
  have hLpos : 0 < L := by omega
  refine ⟨{
    hL := hL
    verts := fun i => wordPrefix hLpos w i.val
    inj := by
      intro i j hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · by_cases hle : j.val - i.val ≤ L / 2
        · apply hno i (j.val - i.val) (by omega) hle
          simp only [subwordProd, show i.val + (j.val - i.val) = j.val by omega, ← hij, inv_mul_cancel]
        · apply hno j (L - (j.val - i.val)) (by omega) (by omega)
          simp only [subwordProd, show j.val + (L - (j.val - i.val)) = L + i.val by omega,
            wordPrefix_add_L hLpos w hw1, hij, inv_mul_cancel]
      · by_cases hle : i.val - j.val ≤ L / 2
        · apply hno j (i.val - j.val) (by omega) hle
          simp only [subwordProd, show j.val + (i.val - j.val) = i.val by omega, hij, inv_mul_cancel]
        · apply hno i (L - (i.val - j.val)) (by omega) (by omega)
          simp only [subwordProd, show i.val + (L - (i.val - j.val)) = L + j.val by omega,
            wordPrefix_add_L hLpos w hw1, ← hij, inv_mul_cancel]
    adj := by
      intro i
      refine ⟨w i, hwS i, ?_⟩
      by_cases hlt : i.val + 1 < L
      · simp only [Nat.mod_eq_of_lt hlt, wordPrefix_succ]
        have hmod : i.val % L = i.val := Nat.mod_eq_of_lt i.isLt
        simp [hmod]
      · have heq : i.val + 1 = L := by omega
        simp only [heq, Nat.mod_self, wordPrefix]
        have hmod : i.val % L = i.val := Nat.mod_eq_of_lt i.isLt
        have hstep : wordPrefix hLpos w i.val * w i = wordPrefix hLpos w (i.val + 1) := by
          rw [wordPrefix_succ]; simp [hmod]
        rw [hstep, heq, hw1]
  }⟩

/-- Theorem 5 (Length-8 Word Criterion):
A closed 8-word in `S` with no cyclic subword of length `1, 2, 3` equal to `1`
yields either `C₄` or `C₈` in `Cay(G, S)`. -/
theorem word_len8_has_c4_or_c8 {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (w : Fin 8 → G) (hwS : ∀ i : Fin 8, w i ∈ S)
    (hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1)
    (hno : ∀ i : Fin 8, ∀ d : ℕ, 1 ≤ d → d ≤ 3 → subwordProd (by omega : 0 < 8) w i.val d ≠ 1) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases h4 : ∃ i : Fin 8, subwordProd (by omega : 0 < 8) w i.val 4 = 1
  · left
    rcases h4 with ⟨i0, hi0⟩
    let u : Fin 4 → G := fun k => w ⟨(i0.val + k.val) % 8, Nat.mod_lt _ (by omega)⟩
    have hu1 : wordPrefix (by omega : 0 < 4) u 4 = 1 := by
      have hsh := subwordProd_shift_eq (by omega : 0 < 8) (by omega : 0 < 4) w i0.val 0 4 (by omega)
      have hmod : i0.val % 8 = i0.val := Nat.mod_eq_of_lt i0.isLt
      have hsh2 : wordPrefix (by omega : 0 < 4) u 4 = subwordProd (by omega : 0 < 8) w i0.val 4 := by
        simpa [u, subwordProd, wordPrefix, hmod] using hsh
      rw [hsh2, hi0]
    exact simpleCycle_of_word (by omega : 3 ≤ 4) u (fun k => hwS _) hu1 (by
      intro k d hd1 hd2
      by_cases hle : k.val + d ≤ 4
      · have hsh := subwordProd_shift_eq (by omega : 0 < 8) (by omega : 0 < 4) w i0.val k.val d hle
        change subwordProd (by omega : 0 < 4) u k.val d ≠ 1
        rw [hsh]
        exact hno ⟨(i0.val + k.val) % 8, Nat.mod_lt _ (by omega)⟩ d hd1 (by omega)
      · intro hwrap
        have hcomp := subwordProd_wrap_eq_one_iff (by omega : 0 < 4) u hu1 k.val d k.isLt (by omega) (by omega) hwrap
        have hsh := subwordProd_shift_eq (by omega : 0 < 8) (by omega : 0 < 4) w i0.val (k.val + d - 4) (4 - d) (by omega)
        change subwordProd (by omega : 0 < 4) u (k.val + d - 4) (4 - d) = 1 at hcomp
        rw [hsh] at hcomp
        exact hno ⟨(i0.val + (k.val + d - 4)) % 8, Nat.mod_lt _ (by omega)⟩ (4 - d) (by omega) (by omega) hcomp)
  · right
    push Not at h4
    exact simpleCycle_of_word (by omega : 3 ≤ 8) w hwS hw1 (by
      intro i d hd1 hd2
      by_cases hd4 : d = 4
      · subst hd4; exact h4 i
      · exact hno i d hd1 (by omega))

/-- Theorem 6 (Length-16 Word Criterion):
A closed 16-word in `S` with no cyclic subword of length `1, 2, 3, 5, 6, 7` equal to `1`
yields `C₄`, `C₈`, or `C₁₆` in `Cay(G, S)`. -/
theorem word_len16_has_c4_or_c8_or_c16 {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (w : Fin 16 → G) (hwS : ∀ i : Fin 16, w i ∈ S)
    (hw1 : wordPrefix (by omega : 0 < 16) w 16 = 1)
    (hno : ∀ i : Fin 16, ∀ d : ℕ, d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 →
      subwordProd (by omega : 0 < 16) w i.val d ≠ 1) :
    HasPow2CycleLe16 (CayleyGraph G S h1 hsym) := by
  by_cases h4 : ∃ i : Fin 16, subwordProd (by omega : 0 < 16) w i.val 4 = 1
  · left
    rcases h4 with ⟨i0, hi0⟩
    let u : Fin 4 → G := fun k => w ⟨(i0.val + k.val) % 16, Nat.mod_lt _ (by omega)⟩
    have hu1 : wordPrefix (by omega : 0 < 4) u 4 = 1 := by
      have hsh := subwordProd_shift_eq (by omega : 0 < 16) (by omega : 0 < 4) w i0.val 0 4 (by omega)
      have hmod : i0.val % 16 = i0.val := Nat.mod_eq_of_lt i0.isLt
      have hsh2 : wordPrefix (by omega : 0 < 4) u 4 = subwordProd (by omega : 0 < 16) w i0.val 4 := by
        simpa [u, subwordProd, wordPrefix, hmod] using hsh
      rw [hsh2, hi0]
    exact simpleCycle_of_word (by omega : 3 ≤ 4) u (fun k => hwS _) hu1 (by
      intro k d hd1 hd2
      by_cases hle : k.val + d ≤ 4
      · have hsh := subwordProd_shift_eq (by omega : 0 < 16) (by omega : 0 < 4) w i0.val k.val d hle
        change subwordProd (by omega : 0 < 4) u k.val d ≠ 1
        rw [hsh]
        exact hno ⟨(i0.val + k.val) % 16, Nat.mod_lt _ (by omega)⟩ d (by omega)
      · intro hwrap
        have hcomp := subwordProd_wrap_eq_one_iff (by omega : 0 < 4) u hu1 k.val d k.isLt (by omega) (by omega) hwrap
        have hsh := subwordProd_shift_eq (by omega : 0 < 16) (by omega : 0 < 4) w i0.val (k.val + d - 4) (4 - d) (by omega)
        change subwordProd (by omega : 0 < 4) u (k.val + d - 4) (4 - d) = 1 at hcomp
        rw [hsh] at hcomp
        exact hno ⟨(i0.val + (k.val + d - 4)) % 16, Nat.mod_lt _ (by omega)⟩ (4 - d) (by omega) hcomp)
  · push Not at h4
    by_cases h8 : ∃ i : Fin 16, subwordProd (by omega : 0 < 16) w i.val 8 = 1
    · right; left
      rcases h8 with ⟨i0, hi0⟩
      let u : Fin 8 → G := fun k => w ⟨(i0.val + k.val) % 16, Nat.mod_lt _ (by omega)⟩
      have hu1 : wordPrefix (by omega : 0 < 8) u 8 = 1 := by
        have hsh := subwordProd_shift_eq (by omega : 0 < 16) (by omega : 0 < 8) w i0.val 0 8 (by omega)
        have hmod : i0.val % 16 = i0.val := Nat.mod_eq_of_lt i0.isLt
        have hsh2 : wordPrefix (by omega : 0 < 8) u 8 = subwordProd (by omega : 0 < 16) w i0.val 8 := by
          simpa [u, subwordProd, wordPrefix, hmod] using hsh
        rw [hsh2, hi0]
      exact simpleCycle_of_word (by omega : 3 ≤ 8) u (fun k => hwS _) hu1 (by
        intro k d hd1 hd2
        by_cases hle : k.val + d ≤ 8
        · have hsh := subwordProd_shift_eq (by omega : 0 < 16) (by omega : 0 < 8) w i0.val k.val d hle
          change subwordProd (by omega : 0 < 8) u k.val d ≠ 1
          rw [hsh]
          by_cases hd4 : d = 4
          · subst hd4; exact h4 ⟨(i0.val + k.val) % 16, Nat.mod_lt _ (by omega)⟩
          · exact hno ⟨(i0.val + k.val) % 16, Nat.mod_lt _ (by omega)⟩ d (by omega)
        · intro hwrap
          have hcomp := subwordProd_wrap_eq_one_iff (by omega : 0 < 8) u hu1 k.val d k.isLt (by omega) (by omega) hwrap
          have hsh := subwordProd_shift_eq (by omega : 0 < 16) (by omega : 0 < 8) w i0.val (k.val + d - 8) (8 - d) (by omega)
          change subwordProd (by omega : 0 < 8) u (k.val + d - 8) (8 - d) = 1 at hcomp
          rw [hsh] at hcomp
          by_cases hd4 : 8 - d = 4
          · rw [hd4] at hcomp; exact h4 ⟨(i0.val + (k.val + d - 8)) % 16, Nat.mod_lt _ (by omega)⟩ hcomp
          · exact hno ⟨(i0.val + (k.val + d - 8)) % 16, Nat.mod_lt _ (by omega)⟩ (8 - d) (by omega) hcomp)
    · right; right
      push Not at h8
      exact simpleCycle_of_word (by omega : 3 ≤ 16) w hwS hw1 (by
        intro i d hd1 hd2
        by_cases hd4 : d = 4
        · subst hd4; exact h4 i
        · by_cases hd8 : d = 8
          · subst hd8; exact h8 i
          · exact hno i d (by omega))

/-- Theorem 7: Two commuting distinct non-inverse generators give a simple `C₄`. -/
theorem cayley_c4_of_commuting {G : Type*} [Group G] {S : Set G}
    {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (habinv : a ≠ b⁻¹)
    (hcomm : a * b = b * a) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) := by
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hab1 : a * b ≠ 1 := fun h => habinv (eq_inv_of_mul_eq_one_left h)
  let w : Fin 4 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => a⁻¹ | _ => b⁻¹
  have hwS : ∀ i : Fin 4, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hsym]
  have hw1 : wordPrefix (by omega : 0 < 4) w 4 = 1 := by
    simp only [wordPrefix, w, one_mul]
    rw [hcomm]; group
  exact simpleCycle_of_word (by omega : 3 ≤ 4) w hwS hw1 (by
    intro i d hd1 hd2
    have hd : d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl
    · fin_cases i <;> simp only [subwordProd_succ, subwordProd_zero, one_mul, w]
      · exact ha1
      · exact hb1
      · simpa using ha1
      · simpa using hb1
    · fin_cases i <;> simp only [subwordProd_succ, subwordProd_zero, one_mul, w]
      · exact hab1
      · intro h; exact hab (eq_of_mul_inv_eq_one h).symm
      · intro h; apply hab1
        have : (b * a)⁻¹ = 1 := by simpa [mul_inv_rev] using h
        have hba : b * a = 1 := inv_eq_one.mp this
        rwa [hcomm]
      · intro h; exact hab (eq_of_inv_mul_eq_one h).symm)

/-! ### 4. Helper Lemmas for Length-1, 2, 3, 5, 6, 7 Subword Evaluation -/

private lemma subwordProd_1 {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i : ℕ) :
    subwordProd hL w i 1 = w ⟨i % L, Nat.mod_lt _ hL⟩ := by
  rw [subwordProd_succ, subwordProd_zero, one_mul, add_zero]

private lemma subwordProd_2 {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i : ℕ) :
    subwordProd hL w i 2 =
      w ⟨i % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 1) % L, Nat.mod_lt _ hL⟩ := by
  rw [subwordProd_succ, subwordProd_succ, subwordProd_zero, one_mul]; rfl

private lemma subwordProd_3 {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i : ℕ) :
    subwordProd hL w i 3 =
      w ⟨i % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 1) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 2) % L, Nat.mod_lt _ hL⟩ := by
  rw [subwordProd_succ, subwordProd_2]

private lemma subwordProd_5 {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i : ℕ) :
    subwordProd hL w i 5 =
      w ⟨i % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 1) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 2) % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 3) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 4) % L, Nat.mod_lt _ hL⟩ := by
  rw [subwordProd_succ, subwordProd_succ, subwordProd_3]

private lemma subwordProd_6 {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i : ℕ) :
    subwordProd hL w i 6 =
      w ⟨i % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 1) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 2) % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 3) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 4) % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 5) % L, Nat.mod_lt _ hL⟩ := by
  rw [subwordProd_succ, subwordProd_5]

private lemma subwordProd_7 {G : Type*} [Group G] {L : ℕ} (hL : 0 < L) (w : Fin L → G) (i : ℕ) :
    subwordProd hL w i 7 =
      w ⟨i % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 1) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 2) % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 3) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 4) % L, Nat.mod_lt _ hL⟩ * w ⟨(i + 5) % L, Nat.mod_lt _ hL⟩ *
      w ⟨(i + 6) % L, Nat.mod_lt _ hL⟩ := by
  rw [subwordProd_succ, subwordProd_6]

/-! ### 5. Part A: Complete Girth-Free Type-0 Metabelian Closure -/

private lemma comm_of_eq_pow2 {G : Type*} [Group G] {x y : G} (h : x = y * y) :
    x * y = y * x := by
  rw [h]; group

private lemma comm_of_eq_inv_pow2 {G : Type*} [Group G] {x y : G} (h : x = y⁻¹ * y⁻¹) :
    x * y = y * x := by
  rw [h]; group

/-- Theorem 8 (Type-0 Fallback 1): If `a ∈ [G, G]` in a metabelian group with
non-inverse non-involutions `a, b ∈ S`, then `Cay(G, S)` has `C₄` or `C₈`
via `U₈(a) = a b a b⁻¹ a⁻¹ b a⁻¹ b⁻¹`. -/
theorem metabelian_type0_of_mem_derived {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (habinv : a ≠ b⁻¹)
    (haD : a ∈ derivedSubgroup G) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases hcomm : a * b = b * a
  · exact Or.inl (cayley_c4_of_commuting ha hb hab habinv hcomm)
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hbaD : b * a * b⁻¹ ∈ derivedSubgroup G :=
    (derivedSubgroup_normal G).conj_mem a haD b
  have hU8 : a * (b * a * b⁻¹) = (b * a * b⁻¹) * a := hmet a haD (b * a * b⁻¹) hbaD
  let w : Fin 8 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => a | 3 => b⁻¹ | 4 => a⁻¹ | 5 => b | 6 => a⁻¹ | _ => b⁻¹
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hsym]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul]
    calc a * b * a * b⁻¹ * a⁻¹ * b * a⁻¹ * b⁻¹
        = (a * (b * a * b⁻¹)) * ((b * a * b⁻¹) * a)⁻¹ := by group
      _ = 1 := by rw [hU8, mul_inv_cancel]
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact habinv (eq_inv_of_mul_eq_one_left h)
      · exact habinv (eq_inv_of_mul_eq_one_right h)
      · exact hab (eq_of_mul_inv_eq_one h)
      · exact habinv (by have := inv_eq_one.mp (show (a * b)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_left this)
      · exact hab (eq_of_inv_mul_eq_one h)
      · exact hab (eq_of_mul_inv_eq_one h).symm
      · exact habinv (by have := inv_eq_one.mp (show (b * a)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_right this)
      · exact hab (eq_of_inv_mul_eq_one h).symm
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have := congrArg (fun z => a⁻¹ * z * a⁻¹) h; simpa [mul_assoc] using this)).symm
      · exact ha1 (by have := congrArg (fun z => b⁻¹ * z * b) h; simpa [mul_assoc] using this)
      · exact hb1 (inv_eq_one.mp (by have := congrArg (fun z => a⁻¹ * z * a) h; simpa [mul_assoc] using this))
      · exact ha1 (inv_eq_one.mp (by have := congrArg (fun z => b * z * b⁻¹) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_pow2 (show b = a * a by
          have := congrArg (fun z => a * z * a) h; simpa [mul_assoc] using this)).symm
      · exact ha1 (inv_eq_one.mp (by have := congrArg (fun z => b⁻¹ * z * b) h; simpa [mul_assoc] using this))
      · exact hb1 (inv_eq_one.mp (by have := congrArg (fun z => a * z * a⁻¹) h; simpa [mul_assoc] using this))
      · exact ha1 (by have := congrArg (fun z => b * z * b⁻¹) h; simpa [mul_assoc] using this))

/-- Theorem 9 (Type-0 Fallback 2): If `a * b ∈ [G, G]` in a metabelian group with
non-inverse non-involutions `a, b ∈ S`, then `Cay(G, S)` has `C₄` or `C₈`
via `U₈(ab) = a b b a b⁻¹ a⁻¹ a⁻¹ b⁻¹`. -/
theorem metabelian_type0_of_mul_mem_derived {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (habinv : a ≠ b⁻¹)
    (habD : a * b ∈ derivedSubgroup G) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases hcomm : a * b = b * a
  · exact Or.inl (cayley_c4_of_commuting ha hb hab habinv hcomm)
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hbaD : b * a ∈ derivedSubgroup G := by
    have hconj := (derivedSubgroup_normal G).conj_mem (a * b) habD b
    simpa [mul_assoc] using hconj
  have hU8 : (a * b) * (b * a) = (b * a) * (a * b) := hmet (a * b) habD (b * a) hbaD
  let w : Fin 8 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => b | 3 => a | 4 => b⁻¹ | 5 => a⁻¹ | 6 => a⁻¹ | _ => b⁻¹
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hsym]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul]
    calc a * b * b * a * b⁻¹ * a⁻¹ * a⁻¹ * b⁻¹
        = ((a * b) * (b * a)) * ((b * a) * (a * b))⁻¹ := by group
      _ = 1 := by rw [hU8, mul_inv_cancel]
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact habinv (eq_inv_of_mul_eq_one_left h)
      · exact hb2 h
      · exact habinv (eq_inv_of_mul_eq_one_right h)
      · exact hab (eq_of_mul_inv_eq_one h)
      · exact habinv (by have := inv_eq_one.mp (show (a * b)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_left this)
      · exact ha2 (inv_eq_one.mp (by simpa [mul_inv_rev] using h))
      · exact habinv (by have := inv_eq_one.mp (show (b * a)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_right this)
      · exact hab (eq_of_inv_mul_eq_one h).symm
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have := congrArg (fun z => z * b⁻¹ * b⁻¹) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have := congrArg (fun z => b⁻¹ * b⁻¹ * z) h; simpa [mul_assoc] using this))
      · exact ha1 (by have := congrArg (fun z => b⁻¹ * z * b) h; simpa [mul_assoc] using this)
      · exact hb1 (inv_eq_one.mp (by have := congrArg (fun z => a⁻¹ * z * a) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have := congrArg (fun z => b * z) h; simpa [mul_assoc] using this.symm)).symm
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have := congrArg (fun z => z * b) h; simpa [mul_assoc] using this.symm)).symm
      · exact hb1 (inv_eq_one.mp (by have := congrArg (fun z => a * z * a⁻¹) h; simpa [mul_assoc] using this))
      · exact ha1 (by have := congrArg (fun z => b * z * b⁻¹) h; simpa [mul_assoc] using this))

/-- Theorem 10 (Type-0 Fallback 3 — Klein-Bottle Relation):
If `a * b * b * a = b * b` (no metabelian hypothesis needed!), then `Cay(G, S)` has `C₄` or `C₈`
via `K₈ = a a b b a a b⁻¹ b⁻¹`. -/
theorem cayley_type0_of_klein_rel {G : Type*} [Group G]
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (habinv : a ≠ b⁻¹)
    (hklein : a * b * b * a = b * b) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases hcomm : a * b = b * a
  · exact Or.inl (cayley_c4_of_commuting ha hb hab habinv hcomm)
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hrel : a * a * b * b * a * a = b * b := by
    calc a * a * b * b * a * a
        = a * (a * b * b * a) * a := by group
      _ = a * (b * b) * a := by rw [hklein]
      _ = a * b * b * a := by group
      _ = b * b := hklein
  let w : Fin 8 → G := fun i => match i.val with
    | 0 => a | 1 => a | 2 => b | 3 => b | 4 => a | 5 => a | 6 => b⁻¹ | _ => b⁻¹
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hsym]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul]
    calc a * a * b * b * a * a * b⁻¹ * b⁻¹
        = (a * a * b * b * a * a) * (b * b)⁻¹ := by group
      _ = 1 := by rw [hrel, mul_inv_cancel]
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact ha2 h
      · exact habinv (eq_inv_of_mul_eq_one_left h)
      · exact hb2 h
      · exact habinv (eq_inv_of_mul_eq_one_right h)
      · exact ha2 h
      · exact hab (eq_of_mul_inv_eq_one h)
      · exact hb2 (inv_eq_one.mp (by simpa [mul_inv_rev] using h))
      · exact hab (eq_of_inv_mul_eq_one h).symm
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have := congrArg (fun z => a⁻¹ * a⁻¹ * z) h; simpa [mul_assoc] using this)).symm
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have := congrArg (fun z => z * b⁻¹ * b⁻¹) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have := congrArg (fun z => b⁻¹ * b⁻¹ * z) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have := congrArg (fun z => z * a⁻¹ * a⁻¹) h; simpa [mul_assoc] using this)).symm
      · exact hcomm (comm_of_eq_pow2 (show b = a * a by
          have := congrArg (fun z => z * b) h; simpa [mul_assoc] using this.symm)).symm
      · exact hcomm (comm_of_eq_pow2 (show a = b * b by
          have := congrArg (fun z => z * b * b) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_pow2 (show a = b * b by
          have := congrArg (fun z => b * b * z) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_pow2 (show b = a * a by
          have := congrArg (fun z => b * z) h; simpa [mul_assoc] using this.symm)).symm)

/-- Theorem 11 (Type-0 Fallback 4 — Cyclotomic-6 Metabelian Relation):
If `a * b * b * a = b` in a metabelian group, then `a⁻¹ b⁻¹ a b⁻¹ a b a⁻¹ b = 1`,
yielding `C₄` or `C₈` in `Cay(G, S)` with zero length-3 obstacles. -/
theorem metabelian_type0_of_cyclo6_rel {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (habinv : a ≠ b⁻¹)
    (hcyc : a * b * b * a = b) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases hcomm : a * b = b * a
  · exact Or.inl (cayley_c4_of_commuting ha hb hab habinv hcomm)
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  let c0 : G := b * a * a
  have hc0D : c0 ∈ derivedSubgroup G := by
    apply mem_derived_of_quot_eq_one
    have hq : ((a * b * b * a : G) : G ⧸ derivedSubgroup G) = (b : G ⧸ derivedSubgroup G) :=
      congrArg (QuotientGroup.mk' (derivedSubgroup G)) hcyc
    simp only [c0, QuotientGroup.mk_mul] at hq ⊢
    set qa : G ⧸ derivedSubgroup G := QuotientGroup.mk a
    set qb : G ⧸ derivedSubgroup G := QuotientGroup.mk b
    have hre : qb * (qb * qa * qa) = qb * 1 := by
      calc qb * (qb * qa * qa)
          = qa * qb * qb * qa := by ac_rfl
        _ = qb * 1 := by rw [hq, mul_one]
    exact mul_left_cancel hre
  let conjA : G → G := fun x => a * x * a⁻¹
  let cm1 : G := a⁻¹ * c0 * a
  let c1 : G := conjA c0
  let c2 : G := conjA c1
  let c3 : G := conjA c2
  let c4 : G := conjA c3
  let c5 : G := conjA c4
  have hconjD : ∀ x ∈ derivedSubgroup G, conjA x ∈ derivedSubgroup G :=
    fun x hx => (derivedSubgroup_normal G).conj_mem x hx a
  have hc1D : c1 ∈ derivedSubgroup G := hconjD c0 hc0D
  have hc2D : c2 ∈ derivedSubgroup G := hconjD c1 hc1D
  have hb_eq : b = c0 * a⁻¹ * a⁻¹ := by simp only [c0]; group
  have hrel0 : c1 * cm1 = c0 := by
    have h1' : a * (c0 * a⁻¹ * a⁻¹) * (c0 * a⁻¹ * a⁻¹) * a = c0 * a⁻¹ * a⁻¹ := by
      simpa [← hb_eq] using hcyc
    have h2' := congrArg (· * a * a) h1'
    simpa only [c1, cm1, conjA, mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one, one_mul] using h2'
  have hconj_mul : ∀ x y : G, conjA (x * y) = conjA x * conjA y := fun x y => by
    simp only [conjA]; group
  have hrel1 : c2 * c0 = c1 := by
    have := congrArg conjA hrel0
    rw [hconj_mul] at this
    have hcm1_eq : conjA cm1 = c0 := by simp only [conjA, cm1]; group
    simpa only [c1, c2, hcm1_eq] using this
  have hrel2 : c3 * c1 = c2 := by
    have := congrArg conjA hrel1
    rw [hconj_mul] at this
    simpa only [c1, c2, c3] using this
  have h30 : c3 * c0 = 1 := by
    have hmul : (c3 * c1) * (c2 * c0) = c2 * c1 := by rw [hrel2, hrel1]
    have hre : (c3 * c0) * (c1 * c2) = 1 * (c1 * c2) := by
      calc (c3 * c0) * (c1 * c2)
          = c3 * (c0 * c1) * c2 := by group
        _ = c3 * (c1 * c0) * c2 := by rw [hmet c0 hc0D c1 hc1D]
        _ = (c3 * c1) * (c0 * c2) := by group
        _ = (c3 * c1) * (c2 * c0) := by rw [hmet c0 hc0D c2 hc2D]
        _ = c2 * c1 := hmul
        _ = c1 * c2 := hmet c2 hc2D c1 hc1D
        _ = 1 * (c1 * c2) := (one_mul _).symm
    exact mul_right_cancel hre
  have h41 : c4 * c1 = 1 := by
    have := congrArg conjA h30
    rw [hconj_mul] at this
    have h1eq : conjA 1 = 1 := by simp [conjA]
    simpa only [c1, c4, h1eq] using this
  have h52 : c5 * c2 = 1 := by
    have := congrArg conjA h41
    rw [hconj_mul] at this
    have h1eq : conjA 1 = 1 := by simp [conjA]
    simpa only [c2, c5, h1eq] using this
  let w : Fin 8 → G := fun i => match i.val with
    | 0 => a⁻¹ | 1 => b⁻¹ | 2 => a | 3 => b⁻¹ | 4 => a | 5 => b | 6 => a⁻¹ | _ => b
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hsym]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul]
    have hbinv : b⁻¹ = a * a * c0⁻¹ := by
      rw [hb_eq, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    have hexpand : a⁻¹ * b⁻¹ * a * b⁻¹ * a * b * a⁻¹ * b = (c4 * c1)⁻¹ * (c5 * c2) := by
      have h1' : a⁻¹ * b⁻¹ * a * b⁻¹ * a * b * a⁻¹ * b =
          a⁻¹ * (a * a * c0⁻¹) * a * (a * a * c0⁻¹) * a * (c0 * a⁻¹ * a⁻¹) * a⁻¹ * (c0 * a⁻¹ * a⁻¹) := by
        rw [hbinv, hb_eq]
      rw [h1']
      simp only [c5, c4, c3, c2, c1, conjA, mul_inv_rev]
      group
    rw [hexpand, h41, h52]; simp
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact habinv (by have := inv_eq_one.mp (show (b * a)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_right this)
      · exact hab (eq_of_inv_mul_eq_one h).symm
      · exact hab (eq_of_mul_inv_eq_one h)
      · exact hab (eq_of_inv_mul_eq_one h).symm
      · exact habinv (eq_inv_of_mul_eq_one_left h)
      · exact hab (eq_of_mul_inv_eq_one h).symm
      · exact hab (eq_of_inv_mul_eq_one h)
      · exact hab (eq_of_mul_inv_eq_one h).symm
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hb1 (inv_eq_one.mp (by have := congrArg (fun z => a * z * a⁻¹) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_pow2 (show a = b * b by
          have := congrArg (fun z => b * z * b) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_pow2 (show b = a * a by
          have h1' := congrArg (fun z => a⁻¹ * z * a⁻¹) h
          have h2' : b⁻¹ = a⁻¹ * a⁻¹ := by simpa [mul_assoc] using h1'
          have h3' := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, mul_assoc] using h3')).symm
      · exact ha1 (by have := congrArg (fun z => b * z * b⁻¹) h; simpa [mul_assoc] using this)
      · exact hb1 (by have := congrArg (fun z => a⁻¹ * z * a) h; simpa [mul_assoc] using this)
      · exact hcomm (comm_of_eq_pow2 (show a = b * b by
          have h1' := congrArg (fun z => b⁻¹ * z * b⁻¹) h
          have h2' : a⁻¹ = b⁻¹ * b⁻¹ := by simpa [mul_assoc] using h1'
          have h3' := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, mul_assoc] using h3'))
      · exact hcomm (comm_of_eq_pow2 (show b = a * a by
          have := congrArg (fun z => a * z * a) h; simpa [mul_assoc] using this)).symm
      · exact ha1 (inv_eq_one.mp (by have := congrArg (fun z => b⁻¹ * z * b) h; simpa [mul_assoc] using this)))

set_option maxHeartbeats 800000 in
/-- Theorem 12 (MASTER THEOREM 1 — Complete Girth-Free Type-0 Metabelian Closure):
For ANY metabelian group `G` (finite or infinite, arbitrary girth) and ANY symmetric
`S ⊆ G \ {1}` containing two distinct non-inverse non-involutions `a, b ∈ S`,
`Cay(G, S)` contains a simple cycle of length `4`, `8`, or `16`. -/
theorem metabelian_type0_erdos_gyarfas {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S)
    (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (habinv : a ≠ b⁻¹) :
    HasPow2CycleLe16 (CayleyGraph G S h1 hsym) := by
  by_contra hno
  have hno48 : ∀ h : Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
                     Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8), False := by
    intro h; rcases h with h4 | h8
    · exact hno (Or.inl h4)
    · exact hno (Or.inr (Or.inl h8))
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hba : b ≠ a := hab.symm
  have hbainv : b ≠ a⁻¹ := fun h => habinv (by rw [h, inv_inv])
  have hcomm : a * b ≠ b * a := fun h => hno48 (Or.inl (cayley_c4_of_commuting ha hb hab habinv h))
  have haD : a ∉ derivedSubgroup G := fun h =>
    hno48 (metabelian_type0_of_mem_derived hmet ha hb hab habinv h)
  have hbD : b ∉ derivedSubgroup G := fun h =>
    hno48 (metabelian_type0_of_mem_derived hmet hb ha hba hbainv h)
  have habD : a * b ∉ derivedSubgroup G := fun h =>
    hno48 (metabelian_type0_of_mul_mem_derived hmet ha hb ha2 hb2 hab habinv h)
  have hkleinA : a * b * b * a ≠ b * b := fun h =>
    hno48 (cayley_type0_of_klein_rel ha hb ha2 hb2 hab habinv h)
  have hkleinB : b * a * a * b ≠ a * a := fun h =>
    hno48 (cayley_type0_of_klein_rel hb ha hb2 ha2 hba hbainv h)
  have hcycA : a * b * b * a ≠ b := fun h =>
    hno48 (metabelian_type0_of_cyclo6_rel hmet ha hb hab habinv h)
  have hcycB : b * a * a * b ≠ a := fun h =>
    hno48 (metabelian_type0_of_cyclo6_rel hmet hb ha hba hbainv h)
  set qa : G ⧸ derivedSubgroup G := QuotientGroup.mk a
  set qb : G ⧸ derivedSubgroup G := QuotientGroup.mk b
  have hqa1 : qa ≠ 1 := fun h => haD (mem_derived_of_quot_eq_one h)
  have hqb1 : qb ≠ 1 := fun h => hbD (mem_derived_of_quot_eq_one h)
  have hqab1 : qa * qb ≠ 1 := fun h => habD (mem_derived_of_quot_eq_one (by simpa [qa, qb] using h))
  let w : Fin 16 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => a⁻¹ | 3 => b⁻¹
    | 4 => a⁻¹ | 5 => b⁻¹ | 6 => a | 7 => b
    | 8 => b | 9 => a | 10 => b⁻¹ | 11 => a⁻¹
    | 12 => b⁻¹ | 13 => a⁻¹ | 14 => b | _ => a
  have hwS : ∀ i : Fin 16, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hsym]
  have hw1 : wordPrefix (by omega : 0 < 16) w 16 = 1 := by
    simp only [wordPrefix, w, one_mul]
    have huD : a * b * a⁻¹ * b⁻¹ ∈ derivedSubgroup G := mem_derivedSubgroup_comm a b
    have hvD : a⁻¹ * b⁻¹ * a * b ∈ derivedSubgroup G := by
      simpa using mem_derivedSubgroup_comm a⁻¹ b⁻¹
    have huv := hmet _ huD _ hvD
    calc a * b * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * a * b * b * a * b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b * a
        = ((a * b * a⁻¹ * b⁻¹) * (a⁻¹ * b⁻¹ * a * b)) *
          ((a⁻¹ * b⁻¹ * a * b) * (a * b * a⁻¹ * b⁻¹))⁻¹ := by group
      _ = 1 := by rw [huv, mul_inv_cancel]
  have hmk : ∀ x : G, x = 1 → (x : G ⧸ derivedSubgroup G) = 1 := fun x hx => by rw [hx]; rfl
  apply hno
  exact word_len16_has_c4_or_c8_or_c16 w hwS hw1 (by
    intro i d hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact habinv (eq_inv_of_mul_eq_one_left h)
      · exact hab (eq_of_mul_inv_eq_one h).symm
      · exact habinv (by have := inv_eq_one.mp (show (b * a)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_right this)
      · exact habinv (by have := inv_eq_one.mp (show (a * b)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_left this)
      · exact habinv (by have := inv_eq_one.mp (show (b * a)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_right this)
      · exact hab (eq_of_inv_mul_eq_one h).symm
      · exact habinv (eq_inv_of_mul_eq_one_left h)
      · exact hb2 h
      · exact habinv (eq_inv_of_mul_eq_one_right h)
      · exact hab (eq_of_mul_inv_eq_one h)
      · exact habinv (by have := inv_eq_one.mp (show (a * b)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_left this)
      · exact habinv (by have := inv_eq_one.mp (show (b * a)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_right this)
      · exact habinv (by have := inv_eq_one.mp (show (a * b)⁻¹ = 1 by simpa [mul_inv_rev] using h); exact eq_inv_of_mul_eq_one_left this)
      · exact hab (eq_of_inv_mul_eq_one h)
      · exact habinv (eq_inv_of_mul_eq_one_right h)
      · exact ha2 h
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hb1 (by have := congrArg (fun z => a⁻¹ * z * a) h; simpa [mul_assoc] using this)
      · exact ha1 (inv_eq_one.mp (by have := congrArg (fun z => b⁻¹ * z * b) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have h1' := congrArg (fun z => a * z * a) h
          have h2' : b⁻¹ = a * a := by simpa [mul_assoc] using h1'
          have h3' := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, mul_assoc] using h3')).symm
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have h1' := congrArg (fun z => b * z * b) h
          have h2' : a⁻¹ = b * b := by simpa [mul_assoc] using h1'
          have h3' := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, mul_assoc] using h3'))
      · exact hb1 (inv_eq_one.mp (by have := congrArg (fun z => a * z * a⁻¹) h; simpa [mul_assoc] using this))
      · exact ha1 (by have := congrArg (fun z => b * z * b⁻¹) h; simpa [mul_assoc] using this)
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have := congrArg (fun z => z * b⁻¹ * b⁻¹) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have := congrArg (fun z => b⁻¹ * b⁻¹ * z) h; simpa [mul_assoc] using this))
      · exact ha1 (by have := congrArg (fun z => b⁻¹ * z * b) h; simpa [mul_assoc] using this)
      · exact hb1 (inv_eq_one.mp (by have := congrArg (fun z => a⁻¹ * z * a) h; simpa [mul_assoc] using this))
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have h1' := congrArg (fun z => b * z * b) h
          have h2' : a⁻¹ = b * b := by simpa [mul_assoc] using h1'
          have h3' := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, mul_assoc] using h3'))
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have h1' := congrArg (fun z => a * z * a) h
          have h2' : b⁻¹ = a * a := by simpa [mul_assoc] using h1'
          have h3' := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, mul_assoc] using h3')).symm
      · exact ha1 (inv_eq_one.mp (by have := congrArg (fun z => b * z * b⁻¹) h; simpa [mul_assoc] using this))
      · exact hb1 (by have := congrArg (fun z => a * z * a⁻¹) h; simpa [mul_assoc] using this)
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have := congrArg (fun z => z * a⁻¹ * a⁻¹) h; simpa [mul_assoc] using this)).symm
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have := congrArg (fun z => a⁻¹ * a⁻¹ * z) h; simpa [mul_assoc] using this)).symm
    · fin_cases i <;> simp only [subwordProd_5, w] <;> intro h
      · exact ha1 (inv_eq_one.mp (by
          have h1' := congrArg (fun z => a⁻¹ * z * a) h
          have h2' : b * a⁻¹ * b⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => b⁻¹ * z * b) h2'
          simpa [mul_assoc] using h3'))
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have h1' := congrArg (fun z => b⁻¹ * z * b) h
          have h2' : a⁻¹ * b⁻¹ * a⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => a * z * a) h2'
          have h4' : b⁻¹ = a * a := by simpa [mul_assoc] using h3'
          have h5' := congrArg (·⁻¹) h4'
          simpa [mul_inv_rev, mul_assoc] using h5')).symm
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have h1' := congrArg (fun z => a * z * a⁻¹) h
          have h2' : b⁻¹ * a⁻¹ * b⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => b * z * b) h2'
          have h4' : a⁻¹ = b * b := by simpa [mul_assoc] using h3'
          have h5' := congrArg (·⁻¹) h4'
          simpa [mul_inv_rev, mul_assoc] using h5'))
      · exact hb1 (inv_eq_one.mp (by
          have h1' := congrArg (fun z => b * z * b⁻¹) h
          have h2' : a⁻¹ * b⁻¹ * a = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => a * z * a⁻¹) h2'
          simpa [mul_assoc] using h3'))
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc qb = (qa⁻¹ * qa) * (qb⁻¹ * qb) * qb := by group
            _ = qa⁻¹ * qb⁻¹ * qa * qb * qb := by ac_rfl
            _ = 1 := hq)
      · exact hcycA (by
          have h1' := congrArg (fun z => b * z) h
          simpa [mul_assoc] using h1')
      · exact hcycA (by
          have h1' := congrArg (fun z => z * b) h
          simpa [mul_assoc] using h1')
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc qb = qb * (qb * qb⁻¹) * (qa * qa⁻¹) := by group
            _ = qb * qb * qa * qb⁻¹ * qa⁻¹ := by ac_rfl
            _ = 1 := hq)
      · exact hb1 (inv_eq_one.mp (by
          have h1' := congrArg (fun z => b⁻¹ * z * b) h
          have h2' : a * b⁻¹ * a⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => a⁻¹ * z * a) h2'
          simpa [mul_assoc] using h3'))
      · exact hcomm (comm_of_eq_inv_pow2 (show a = b⁻¹ * b⁻¹ by
          have h1' := congrArg (fun z => a⁻¹ * z * a) h
          have h2' : b⁻¹ * a⁻¹ * b⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => b * z * b) h2'
          have h4' : a⁻¹ = b * b := by simpa [mul_assoc] using h3'
          have h5' := congrArg (·⁻¹) h4'
          simpa [mul_inv_rev, mul_assoc] using h5'))
      · exact hcomm (comm_of_eq_inv_pow2 (show b = a⁻¹ * a⁻¹ by
          have h1' := congrArg (fun z => b * z * b⁻¹) h
          have h2' : a⁻¹ * b⁻¹ * a⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => a * z * a) h2'
          have h4' : b⁻¹ = a * a := by simpa [mul_assoc] using h3'
          have h5' := congrArg (·⁻¹) h4'
          simpa [mul_inv_rev, mul_assoc] using h5')).symm
      · exact ha1 (inv_eq_one.mp (by
          have h1' := congrArg (fun z => a * z * a⁻¹) h
          have h2' : b⁻¹ * a⁻¹ * b = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => b * z * b⁻¹) h2'
          simpa [mul_assoc] using h3'))
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc qa = (qb⁻¹ * qb) * (qa⁻¹ * qa) * qa := by group
            _ = qb⁻¹ * qa⁻¹ * qb * qa * qa := by ac_rfl
            _ = 1 := hq)
      · exact hcycB (by
          have h1' := congrArg (fun z => a * z) h
          simpa [mul_assoc] using h1')
      · exact hcycB (by
          have h1' := congrArg (fun z => z * a) h
          simpa [mul_assoc] using h1')
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc qa = qa * (qa * qa⁻¹) * (qb * qb⁻¹) := by group
            _ = qa * qa * qb * qa⁻¹ * qb⁻¹ := by ac_rfl
            _ = 1 := hq)
    · fin_cases i <;> simp only [subwordProd_6, w] <;> intro h
      · exact hqab1 (inv_eq_one.mp (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc (qa * qb)⁻¹ = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb⁻¹ * qa⁻¹) := by simp [mul_inv_rev]
            _ = qa * qb * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb⁻¹ := by ac_rfl
            _ = 1 := hq))
      · exact hqab1 (inv_eq_one.mp (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc (qa * qb)⁻¹ = (qb * qb⁻¹) * (qa⁻¹ * qa) * (qb⁻¹ * qa⁻¹) := by simp [mul_inv_rev]
            _ = qb * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa := by ac_rfl
            _ = 1 := hq))
      · exact hqab1 (inv_eq_one.mp (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc (qa * qb)⁻¹ = (qb⁻¹ * qa⁻¹) * ((qa⁻¹ * qa) * (qb⁻¹ * qb)) := by simp [mul_inv_rev]
            _ = qa⁻¹ * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa * qb := by ac_rfl
            _ = 1 := hq))
      · exact hcomm (by
          have h1' := congrArg (fun z => b * z * b⁻¹) h
          have h2' : a⁻¹ * b⁻¹ * a * b = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => b * a * z) h2'
          simpa [mul_assoc] using h3')
      · exact habinv (eq_inv_of_mul_eq_one_left (by
          have h1' := congrArg (fun z => a * z * a⁻¹) h
          have h2' : b⁻¹ * a * b * b = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => b * z * b⁻¹) h2'
          simpa [mul_assoc] using h3'))
      · exact hkleinA (by
          have h1' := congrArg (fun z => b * z * b) h
          simpa [mul_assoc] using h1')
      · exact habinv (eq_inv_of_mul_eq_one_right (by
          have h1' := congrArg (fun z => a⁻¹ * z * a) h
          have h2' : b * b * a * b⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => b⁻¹ * z * b) h2'
          simpa [mul_assoc] using h3'))
      · exact hcomm (by
          have h1' := congrArg (fun z => b⁻¹ * z * b) h
          have h2' : b * a * b⁻¹ * a⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => z * a * b) h2'
          simpa [mul_assoc] using h3'.symm)
      · exact hqab1 (inv_eq_one.mp (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc (qa * qb)⁻¹ = (qb * qb⁻¹) * (qa * qa⁻¹) * (qb⁻¹ * qa⁻¹) := by simp [mul_inv_rev]
            _ = qb * qa * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa⁻¹ := by ac_rfl
            _ = 1 := hq))
      · exact hqab1 (inv_eq_one.mp (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc (qa * qb)⁻¹ = (qa * qa⁻¹) * (qb⁻¹ * qb) * (qb⁻¹ * qa⁻¹) := by simp [mul_inv_rev]
            _ = qa * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb := by ac_rfl
            _ = 1 := hq))
      · exact hqab1 (inv_eq_one.mp (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
          calc (qa * qb)⁻¹ = (qb⁻¹ * qa⁻¹) * ((qb⁻¹ * qb) * (qa⁻¹ * qa)) := by simp [mul_inv_rev]
            _ = qb⁻¹ * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb * qa := by ac_rfl
            _ = 1 := hq))
      · exact hcomm (by
          have h1' := congrArg (fun z => a * z * a⁻¹) h
          have h2' : b⁻¹ * a⁻¹ * b * a = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => a * b * z) h2'
          simpa [mul_assoc] using h3'.symm)
      · exact habinv (eq_inv_of_mul_eq_one_right (by
          have h1' := congrArg (fun z => b * z * b⁻¹) h
          have h2' : a⁻¹ * b * a * a = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => a * z * a⁻¹) h2'
          simpa [mul_assoc] using h3'))
      · exact hkleinB (by
          have h1' := congrArg (fun z => a * z * a) h
          simpa [mul_assoc] using h1')
      · exact habinv (eq_inv_of_mul_eq_one_left (by
          have h1' := congrArg (fun z => b⁻¹ * z * b) h
          have h2' : a * a * b * a⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => a⁻¹ * z * a) h2'
          simpa [mul_assoc] using h3'))
      · exact hcomm (by
          have h1' := congrArg (fun z => a⁻¹ * z * a) h
          have h2' : a * b * a⁻¹ * b⁻¹ = 1 := by simpa [mul_assoc] using h1'
          have h3' := congrArg (fun z => z * b * a) h2'
          simpa [mul_assoc] using h3')
    · fin_cases i <;> simp only [subwordProd_7, w] <;> intro h <;>
        (have hq := hmk _ h; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq)
      · exact hqb1 (inv_eq_one.mp (by
          calc qb⁻¹ = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb⁻¹ := by simp
            _ = qa * qb * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa := by ac_rfl
            _ = 1 := hq))
      · exact hqa1 (inv_eq_one.mp (by
          calc qa⁻¹ = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa⁻¹ := by simp
            _ = qb * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa * qb := by ac_rfl
            _ = 1 := hq))
      · exact hqa1 (inv_eq_one.mp (by
          calc qa⁻¹ = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa⁻¹ := by simp
            _ = qa⁻¹ * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa * qb * qb := by ac_rfl
            _ = 1 := hq))
      · exact hqa1 (by
          calc qa = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa := by simp
            _ = qb⁻¹ * qa⁻¹ * qb⁻¹ * qa * qb * qb * qa := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          calc qa = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa := by simp
            _ = qa⁻¹ * qb⁻¹ * qa * qb * qb * qa * qb⁻¹ := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          calc qa = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa := by simp
            _ = qb⁻¹ * qa * qb * qb * qa * qb⁻¹ * qa⁻¹ := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          calc qa = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa := by simp
            _ = qa * qb * qb * qa * qb⁻¹ * qa⁻¹ * qb⁻¹ := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (inv_eq_one.mp (by
          calc qa⁻¹ = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa⁻¹ := by simp
            _ = qb * qb * qa * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa⁻¹ := by ac_rfl
            _ = 1 := hq))
      · exact hqa1 (inv_eq_one.mp (by
          calc qa⁻¹ = (qa * qa⁻¹) * (qb * qb⁻¹) * (qb * qb⁻¹) * qa⁻¹ := by simp
            _ = qb * qa * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb := by ac_rfl
            _ = 1 := hq))
      · exact hqb1 (inv_eq_one.mp (by
          calc qb⁻¹ = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb⁻¹ := by simp
            _ = qa * qb⁻¹ * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb * qa := by ac_rfl
            _ = 1 := hq))
      · exact hqb1 (inv_eq_one.mp (by
          calc qb⁻¹ = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb⁻¹ := by simp
            _ = qb⁻¹ * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb * qa * qa := by ac_rfl
            _ = 1 := hq))
      · exact hqb1 (by
          calc qb = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb := by simp
            _ = qa⁻¹ * qb⁻¹ * qa⁻¹ * qb * qa * qa * qb := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          calc qb = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb := by simp
            _ = qb⁻¹ * qa⁻¹ * qb * qa * qa * qb * qa⁻¹ := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          calc qb = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb := by simp
            _ = qa⁻¹ * qb * qa * qa * qb * qa⁻¹ * qb⁻¹ := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          calc qb = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb := by simp
            _ = qb * qa * qa * qb * qa⁻¹ * qb⁻¹ * qa⁻¹ := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (inv_eq_one.mp (by
          calc qb⁻¹ = (qa * qa⁻¹) * (qa * qa⁻¹) * (qb * qb⁻¹) * qb⁻¹ := by simp
            _ = qa * qa * qb * qa⁻¹ * qb⁻¹ * qa⁻¹ * qb⁻¹ := by ac_rfl
            _ = 1 := hq)))

/-- Theorem 13 (Involution-Free / Odd-Order Metabelian Corollary):
Every metabelian Cayley graph with `|S| ≥ 3` and no involutions in `S`
(in particular every odd-order metabelian group) contains `C₄`, `C₈`, or `C₁₆`. -/
theorem odd_order_metabelian_erdos_gyarfas {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (hnoinv : ∀ s ∈ S, s * s ≠ 1)
    {x y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    HasPow2CycleLe16 (CayleyGraph G S h1 hsym) := by
  by_cases h : x = y⁻¹
  · have hxz_inv : x ≠ z⁻¹ := fun h2 => hyz (inv_injective (h.symm.trans h2))
    exact metabelian_type0_erdos_gyarfas hmet hx hz (hnoinv x hx) (hnoinv z hz) hxz hxz_inv
  · exact metabelian_type0_erdos_gyarfas hmet hx hy (hnoinv x hx) (hnoinv y hy) hxy h

/-! ### 6. Part B: Complete Girth-Free Type-II (3-Involution) Metabelian Closure -/

private lemma inv_eq_self_of_mul_self_eq_one {G : Type*} [Group G] {x : G} (hx : x * x = 1) :
    x⁻¹ = x :=
  (eq_inv_of_mul_eq_one_left hx).symm

private lemma inv_eq_of_mul_right {G : Type*} [Group G] {x y : G} (hy2 : y * y = 1) (h : x * y = 1) :
    x = y := by
  calc x = x * (y * y) := by rw [hy2, mul_one]
    _ = (x * y) * y := by rw [mul_assoc]
    _ = y := by rw [h, one_mul]

private lemma inv_eq_of_mul_left {G : Type*} [Group G] {x y : G} (hx2 : x * x = 1) (h : x * y = 1) :
    y = x := by
  calc y = (x * x) * y := by rw [hx2, one_mul]
    _ = x * (x * y) := by rw [mul_assoc]
    _ = x := by rw [h, mul_one]

private lemma inv_conj_eq_one {G : Type*} [Group G] {x y : G} (hx2 : x * x = 1) (h : x * y * x = 1) :
    y = 1 := by
  calc y = (x * x) * y * (x * x) := by rw [hx2, one_mul, mul_one]
    _ = x * (x * y * x) * x := by group
    _ = 1 := by rw [h, mul_one, hx2]

private lemma inv_conj_eq_one_pair {G : Type*} [Group G] {x y z : G}
    (hx2 : x * x = 1) (hy2 : y * y = 1) (h : x * y * z * y * x = 1) : z = 1 :=
  inv_conj_eq_one hy2 (inv_conj_eq_one hx2 (by simpa [mul_assoc] using h))

private lemma inv_cancel_1 {G : Type*} [Group G] {x : G} (hx : x * x = 1) (y : G) :
    x * (x * y) = y := by
  rw [← mul_assoc, hx, one_mul]

macro "inv_finish1 " h1:ident " using " e:term : tactic =>
  `(tactic| (
    have htmp := $e
    have hr1 := $h1
    try simp only [mul_assoc] at htmp ⊢
    repeat (first | rw [hr1] at htmp | rw [inv_cancel_1 hr1] at htmp | rw [one_mul] at htmp | rw [mul_one] at htmp)
    try simp only [mul_assoc] at htmp ⊢
    exact htmp))

macro "inv_finish2 " h1:ident h2:ident " using " e:term : tactic =>
  `(tactic| (
    have htmp := $e
    have hr1 := $h1
    have hr2 := $h2
    try simp only [mul_assoc] at htmp ⊢
    repeat (first | rw [hr1] at htmp | rw [hr2] at htmp | rw [inv_cancel_1 hr1] at htmp | rw [inv_cancel_1 hr2] at htmp | rw [one_mul] at htmp | rw [mul_one] at htmp)
    try simp only [mul_assoc] at htmp ⊢
    exact htmp))

macro "inv_finish3 " h1:ident h2:ident h3:ident " using " e:term : tactic =>
  `(tactic| (
    have htmp := $e
    have hr1 := $h1
    have hr2 := $h2
    have hr3 := $h3
    try simp only [mul_assoc] at htmp ⊢
    repeat (first | rw [hr1] at htmp | rw [hr2] at htmp | rw [hr3] at htmp | rw [inv_cancel_1 hr1] at htmp | rw [inv_cancel_1 hr2] at htmp | rw [inv_cancel_1 hr3] at htmp | rw [one_mul] at htmp | rw [mul_one] at htmp)
    try simp only [mul_assoc] at htmp ⊢
    exact htmp))

/-- Theorem 14: Two distinct involutions `a, b ∈ S` with `(a * b)^4 = 1` give `C₄` or `C₈`. -/
theorem cayley_inv_c4_or_c8_of_pow4 {G : Type*} [Group G]
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hpow4 : (a * b) * (a * b) * (a * b) * (a * b) = 1) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  let w : Fin 8 → G := fun i => if i.val % 2 = 0 then a else b
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul]
    simpa [mul_assoc] using hpow4
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact ha1 (inv_conj_eq_one hb2 h)
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact ha1 (inv_conj_eq_one hb2 h)
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact ha1 (inv_conj_eq_one hb2 h)
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact ha1 (inv_conj_eq_one hb2 h))

/-- Theorem 15: If an involution `a ∈ S` lies in `[G, G]` in a metabelian group
with another involution `b ∈ S`, then `Cay(G, S)` has `C₄` or `C₈`. -/
theorem metabelian_inv_of_mem_derived {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (haD : a ∈ derivedSubgroup G) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  have hb_inv : b⁻¹ = b := inv_eq_self_of_mul_self_eq_one hb2
  have hbaD : b * a * b ∈ derivedSubgroup G := by
    have := (derivedSubgroup_normal G).conj_mem a haD b
    simpa [hb_inv] using this
  have hcomm : a * (b * a * b) = (b * a * b) * a := hmet a haD (b * a * b) hbaD
  have hpow4 : (a * b) * (a * b) * (a * b) * (a * b) = 1 := by
    calc (a * b) * (a * b) * (a * b) * (a * b)
        = (a * (b * a * b)) * (a * (b * a * b)) := by group
      _ = (a * (b * a * b)) * ((b * a * b) * a) := by rw [hcomm]
      _ = a * b * a * (b * b) * a * b * a := by group
      _ = a * b * (a * a) * b * a := by rw [hb2]; group
      _ = a * (b * b) * a := by rw [ha2]; group
      _ = a * a := by rw [hb2]; group
      _ = 1 := ha2
  exact cayley_inv_c4_or_c8_of_pow4 ha hb hab ha2 hb2 hpow4

private lemma inv_comm_of_abc_eq_one {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) (h : a * b * c = 1) :
    a * b = b * a := by
  have hc_eq : c = b * a := by
    have := congrArg (fun z => b * a * z) h
    inv_finish2 ha2 hb2 using this
  have hab_eq : a * b = c := by
    have := congrArg (fun z => z * c) h
    inv_finish1 hc2 using this
  exact hab_eq.trans hc_eq

/-- Theorem 16 (Double-Commutation 8-Word Closure):
If three distinct involutions `a, b, c ∈ S` satisfy `c * a * b = a * b * c` and
`a * b * c = b * c * a`, then `a b a b c b c b = 1` gives `C₄` or `C₈`. -/
theorem cayley_inv_c4_or_c8_of_double_comm {G : Type*} [Group G]
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hcab : c * a * b = a * b * c) (habc : a * b * c = b * c * a) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases hcomm_ab : a * b = b * a
  · exact Or.inl (cayley_c4_of_commuting ha hb hab (by rwa [inv_eq_self_of_mul_self_eq_one hb2]) hcomm_ab)
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hc1 : c ≠ 1 := fun h => h1 (h ▸ hc)
  let w : Fin 8 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => a | 3 => b | 4 => c | 5 => b | 6 => c | _ => b
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hc]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul]
    calc a * b * a * b * c * b * c * b
        = a * b * (a * b * c) * b * c * b := by group
      _ = a * b * (b * c * a) * b * c * b := by rw [habc]
      _ = a * (b * b) * (c * a * b) * c * b := by group
      _ = a * 1 * (a * b * c) * c * b := by rw [hb2, hcab]
      _ = (a * a) * b * (c * c) * b := by group
      _ = b * b := by rw [ha2, hc2]; group
      _ = 1 := hb2
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1, hc1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact ha1 (inv_conj_eq_one hb2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 h)
      · exact hc1 (inv_conj_eq_one hb2 h)
      · exact hb1 (inv_conj_eq_one hc2 h)
      · exact hc1 (inv_conj_eq_one hb2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
            inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv))
      · exact ha1 (inv_conj_eq_one hb2 h))

/-- Theorem 17 (Dihedral Length-6 Relation Closure):
If three distinct involutions `a, b, c ∈ S` satisfy `a * b * c * b * a * b = 1`,
then `Cay(G, S)` has `C₄` or `C₈` via `acabcbcb = 1`. -/
theorem cayley_inv_c4_or_c8_of_dihedral_rel {G : Type*} [Group G]
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hrel : a * b * c * b * a * b = 1) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases hcomm_ab : a * b = b * a
  · exact Or.inl (cayley_c4_of_commuting ha hb hab (by rwa [inv_eq_self_of_mul_self_eq_one hb2]) hcomm_ab)
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hc1 : c ≠ 1 := fun h => h1 (h ▸ hc)
  have hc_eq : c = b * a * b * a * b := by
    have h1' := congrArg (fun z => b * a * z * b * a * b) hrel
    inv_finish2 ha2 hb2 using h1'
  let w : Fin 8 → G := fun i => match i.val with
    | 0 => a | 1 => c | 2 => a | 3 => b | 4 => c | 5 => b | 6 => c | _ => b
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hc]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul, hc_eq]
    have hstep1 : a * (b * a * b * a * b) * a * b * (b * a * b * a * b) * b * (b * a * b * a * b) * b
        = a * b * a * b * a * b * a * (b * b) * a * b * a * (b * b) * b * a * b * a * (b * b) := by group
    rw [hstep1, hb2]
    have hstep2 : a * b * a * b * a * b * a * 1 * a * b * a * 1 * b * a * b * a * 1
        = a * b * a * b * a * b * (a * a) * b * a * b * a * b * a := by group
    rw [hstep2, ha2]
    have hstep3 : a * b * a * b * a * b * 1 * b * a * b * a * b * a
        = a * b * a * b * a * (b * b) * a * b * a * b * a := by group
    rw [hstep3, hb2]
    have hstep4 : a * b * a * b * a * 1 * a * b * a * b * a
        = a * b * a * b * (a * a) * b * a * b * a := by group
    rw [hstep4, ha2]
    have hstep5 : a * b * a * b * 1 * b * a * b * a = a * b * a * (b * b) * a * b * a := by group
    rw [hstep5, hb2]
    have hstep6 : a * b * a * 1 * a * b * a = a * b * (a * a) * b * a := by group
    rw [hstep6, ha2]
    have hstep7 : a * b * 1 * b * a = a * (b * b) * a := by group
    rw [hstep7, hb2]
    simpa using ha2
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1, hc1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact hac (inv_eq_of_mul_right hc2 h)
      · exact hac (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hc1 (inv_conj_eq_one ha2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have := congrArg (fun z => c * z * c) h; inv_finish1 hc2 using this))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 h)
      · exact hc1 (inv_conj_eq_one hb2 h)
      · exact hb1 (inv_conj_eq_one hc2 h)
      · exact hc1 (inv_conj_eq_one hb2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
            inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          have h' : c * a * b = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have := congrArg (fun z => c * z * c) h'
          inv_finish1 hc2 using this)))

/-- Theorem 18 (Generalized-Dihedral Cube Relation Closure):
If three distinct involutions `a, b, c ∈ S` satisfy `a * b * c = c * b * a` and
`(a * b)^3 = 1`, then `Cay(G, S)` has `C₄` or `C₈` via `ababcbac = 1`. -/
theorem cayley_inv_c4_or_c8_of_cube_rel {G : Type*} [Group G]
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hgd : a * b * c = c * b * a)
    (hcube : a * b * a * b * a * b = 1) :
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
    Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8) := by
  by_cases hcomm_ab : a * b = b * a
  · exact Or.inl (cayley_c4_of_commuting ha hb hab (by rwa [inv_eq_self_of_mul_self_eq_one hb2]) hcomm_ab)
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hc1 : c ≠ 1 := fun h => h1 (h ▸ hc)
  have hxy : (a * b) * (b * c) = (b * c) * (a * b) := by
    have hinv_eq : c * a = b * a * c * b := by
      have h1' := congrArg (fun z => b * a * z * a) hgd
      inv_finish2 ha2 hb2 using h1'
    have hinv2 := congrArg (·⁻¹) hinv_eq
    have hac_eq : a * c = b * c * a * b := by
      simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
        inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv2
    calc (a * b) * (b * c) = a * (b * b) * c := by group
      _ = a * c := by rw [hb2, mul_one]
      _ = b * c * a * b := hac_eq
      _ = (b * c) * (a * b) := by group
  let w : Fin 8 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => a | 3 => b | 4 => c | 5 => b | 6 => a | _ => c
  have hwS : ∀ i : Fin 8, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hc]
  have hw1 : wordPrefix (by omega : 0 < 8) w 8 = 1 := by
    simp only [wordPrefix, w, one_mul]
    have hac_eq : a * c = (a * b) * (b * c) := by rw [mul_assoc, ← mul_assoc b b c, hb2, one_mul]
    have hcb_bc : (c * b) * (b * c) = 1 := by
      calc (c * b) * (b * c) = c * (b * b) * c := by group
        _ = c * c := by rw [hb2, mul_one]
        _ = 1 := hc2
    have hbc_cb : (b * c) * (c * b) = 1 := by
      calc (b * c) * (c * b) = b * (c * c) * b := by group
        _ = b * b := by rw [hc2, mul_one]
        _ = 1 := hb2
    have hcomm_cb_ab : (c * b) * (a * b) = (a * b) * (c * b) := by
      have h1' := congrArg (fun z => (c * b) * z * (c * b)) hxy
      inv_finish2 hb2 hc2 using h1'
    calc a * b * a * b * c * b * a * c
        = (a * b) * (a * b) * (c * b) * (a * c) := by group
      _ = (a * b) * (a * b) * (c * b) * ((a * b) * (b * c)) := by rw [hac_eq]
      _ = (a * b) * (a * b) * ((c * b) * (a * b)) * (b * c) := by group
      _ = (a * b) * (a * b) * ((a * b) * (c * b)) * (b * c) := by rw [hcomm_cb_ab]
      _ = (a * b * a * b * a * b) * ((c * b) * (b * c)) := by group
      _ = 1 := by rw [hcube, hcb_bc, mul_one]
  exact word_len8_has_c4_or_c8 w hwS hw1 (by
    intro i d hd1 hd3
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1, hc1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hac (inv_eq_of_mul_right hc2 h)
      · exact hac (inv_eq_of_mul_left hc2 h)
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact ha1 (inv_conj_eq_one hb2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 h)
      · exact hc1 (inv_conj_eq_one hb2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
            inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          have h' : c * a * b = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have := congrArg (fun z => c * z * c) h'
          inv_finish1 hc2 using this))
      · exact hc1 (inv_conj_eq_one ha2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have := congrArg (fun z => c * z * c) h; inv_finish1 hc2 using this)))

/-- Theorem 19 (Generalized-Dihedral 3-Involution Closure — No Metabelian Assumption Needed!):
If three distinct involutions `a, b, c ∈ S` satisfy `a * b * c = c * b * a`,
then `Cay(G, S)` contains `C₄`, `C₈`, or `C₁₆`. -/
theorem gendih_three_involution_erdos_gyarfas {G : Type*} [Group G]
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hgd : a * b * c = c * b * a) :
    HasPow2CycleLe16 (CayleyGraph G S h1 hsym) := by
  by_contra hno
  have hno48 : ∀ h : Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
                     Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8), False := by
    intro h; rcases h with h4 | h8
    · exact hno (Or.inl h4)
    · exact hno (Or.inr (Or.inl h8))
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hc1 : c ≠ 1 := fun h => h1 (h ▸ hc)
  have hcomm_ab : a * b ≠ b * a := fun h =>
    hno48 (Or.inl (cayley_c4_of_commuting ha hb hab (by rwa [inv_eq_self_of_mul_self_eq_one hb2]) h))
  have hcomm_ac : a * c ≠ c * a := fun h =>
    hno48 (Or.inl (cayley_c4_of_commuting ha hc hac (by rwa [inv_eq_self_of_mul_self_eq_one hc2]) h))
  have hcomm_bc : b * c ≠ c * b := fun h =>
    hno48 (Or.inl (cayley_c4_of_commuting hb hc hbc (by rwa [inv_eq_self_of_mul_self_eq_one hc2]) h))
  set x : G := a * b
  set y : G := b * c
  have hxinv : x⁻¹ = b * a := by
    simp only [x, mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2, inv_eq_self_of_mul_self_eq_one hb2]
  have hyinv : y⁻¹ = c * b := by
    simp only [y, mul_inv_rev, inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2]
  have hxy_eq_ac : x * y = a * c := by simp only [x, y]; rw [mul_assoc, ← mul_assoc b b c, hb2, one_mul]
  have hxy : x * y = y * x := by
    have hinv_eq : c * a = b * a * c * b := by
      have h1' := congrArg (fun z => b * a * z * a) hgd
      simp only [x] at h1'
      inv_finish2 ha2 hb2 using h1'
    have hinv2 := congrArg (·⁻¹) hinv_eq
    have hac_eq : a * c = b * c * a * b := by
      simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
        inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv2
    simpa only [hxy_eq_ac, x, y, mul_assoc] using hac_eq
  have hax : a * x * a = x⁻¹ := by rw [hxinv]; simp only [x]; rw [← mul_assoc, ha2, one_mul]
  let H : Subgroup G := Subgroup.closure {x, y}
  have hH_comm : ∀ u ∈ H, ∀ v ∈ H, u * v = v * u := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem u' hu' =>
      intro v hv
      induction hv using Subgroup.closure_induction with
      | mem v' hv' =>
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · rfl
        · exact hxy
        · exact hxy.symm
        · rfl
      | one => simp
      | mul v1 v2 _ _ ih1 ih2 => rw [← mul_assoc, ih1, mul_assoc, ih2, ← mul_assoc]
      | inv v1 _ ih1 =>
        have := congrArg (fun z => v1⁻¹ * z * v1⁻¹) ih1.symm
        simpa [mul_assoc] using this
    | one => intro v _; simp
    | mul u1 u2 _ _ ih1 ih2 => intro v hv; rw [mul_assoc, ih2 v hv, ← mul_assoc, ih1 v hv, mul_assoc]
    | inv u1 _ ih1 =>
      intro v hv
      have := congrArg (fun z => u1⁻¹ * z * u1⁻¹) (ih1 v hv).symm
      simpa [mul_assoc] using this
  have hxH : x ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hyH : y ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have ha_not_H : a ∉ H := by
    intro haH
    have hax_comm : a * x = x * a := hH_comm a haH x hxH
    have hxx : x * x = 1 := by
      calc x * x = (a * a) * x * x := by rw [ha2, one_mul]
        _ = a * (a * x) * x := by group
        _ = a * (x * a) * x := by rw [hax_comm]
        _ = (a * x * a) * x := by group
        _ = x⁻¹ * x := by rw [hax]
        _ = 1 := inv_mul_cancel x
    exact hcomm_ab (by
      have := congrArg (fun z => z * b * a) hxx
      simp only [x] at this; inv_finish2 ha2 hb2 using this)
  have hb_ax : b = a * x := by simp only [x]; rw [← mul_assoc, ha2, one_mul]
  have hc_axy : c = a * (x * y) := by rw [hxy_eq_ac, ← mul_assoc, ha2, one_mul]
  have h_odd_ne_one : ∀ u : G, u ∈ H → a * u ≠ 1 := by
    intro u hu h
    apply ha_not_H
    have : a = u⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [this]; exact H.inv_mem hu
  have h_step_even : ∀ s1 s2 : G, (s1 = a ∨ s1 = b ∨ s1 = c) → (s2 = a ∨ s2 = b ∨ s2 = c) → s1 * s2 ∈ H := by
    intro s1 s2 hs1 hs2
    rcases hs1 with hs1' | hs1' | hs1' <;> rcases hs2 with hs2' | hs2' | hs2' <;> rw [hs1', hs2']
    · rw [ha2]; exact H.one_mem
    · exact hxH
    · rw [← hxy_eq_ac]; exact H.mul_mem hxH hyH
    · rw [← hxinv]; exact H.inv_mem hxH
    · rw [hb2]; exact H.one_mem
    · exact hyH
    · have : c * a = (x * y)⁻¹ := by
        rw [hxy_eq_ac, mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2, inv_eq_self_of_mul_self_eq_one hc2]
      rw [this]; exact H.inv_mem (H.mul_mem hxH hyH)
    · rw [← hyinv]; exact H.inv_mem hyH
    · rw [hc2]; exact H.one_mem
  have h_odd3 : ∀ s1 s2 s3 : G, (s1 = a ∨ s1 = b ∨ s1 = c) → (s2 = a ∨ s2 = b ∨ s2 = c) →
      (s3 = a ∨ s3 = b ∨ s3 = c) → s1 * s2 * s3 ≠ 1 := by
    intro s1 s2 s3 h1' h2' h3'
    have h23 : s2 * s3 ∈ H := h_step_even s2 s3 h2' h3'
    rcases h1' with h1'' | h1'' | h1'' <;> rw [h1'']
    · rw [mul_assoc]; exact h_odd_ne_one _ h23
    · rw [hb_ax, mul_assoc, mul_assoc]; exact h_odd_ne_one _ (H.mul_mem hxH h23)
    · rw [hc_axy, mul_assoc, mul_assoc]; exact h_odd_ne_one _ (H.mul_mem (H.mul_mem hxH hyH) h23)
  have h_odd5 : ∀ s1 s2 s3 s4 s5 : G, (s1 = a ∨ s1 = b ∨ s1 = c) → (s2 = a ∨ s2 = b ∨ s2 = c) →
      (s3 = a ∨ s3 = b ∨ s3 = c) → (s4 = a ∨ s4 = b ∨ s4 = c) → (s5 = a ∨ s5 = b ∨ s5 = c) →
      s1 * s2 * s3 * s4 * s5 ≠ 1 := by
    intro s1 s2 s3 s4 s5 h1' h2' h3' h4' h5'
    have h25 : (s2 * s3) * (s4 * s5) ∈ H := H.mul_mem (h_step_even s2 s3 h2' h3') (h_step_even s4 s5 h4' h5')
    rcases h1' with h1'' | h1'' | h1'' <;> rw [h1'']
    · have : a * s2 * s3 * s4 * s5 = a * ((s2 * s3) * (s4 * s5)) := by group
      rw [this]; exact h_odd_ne_one _ h25
    · have : b * s2 * s3 * s4 * s5 = a * (x * ((s2 * s3) * (s4 * s5))) := by rw [hb_ax]; group
      rw [this]; exact h_odd_ne_one _ (H.mul_mem hxH h25)
    · have : c * s2 * s3 * s4 * s5 = a * ((x * y) * ((s2 * s3) * (s4 * s5))) := by rw [hc_axy]; group
      rw [this]; exact h_odd_ne_one _ (H.mul_mem (H.mul_mem hxH hyH) h25)
  have h_odd7 : ∀ s1 s2 s3 s4 s5 s6 s7 : G, (s1 = a ∨ s1 = b ∨ s1 = c) → (s2 = a ∨ s2 = b ∨ s2 = c) →
      (s3 = a ∨ s3 = b ∨ s3 = c) → (s4 = a ∨ s4 = b ∨ s4 = c) → (s5 = a ∨ s5 = b ∨ s5 = c) →
      (s6 = a ∨ s6 = b ∨ s6 = c) → (s7 = a ∨ s7 = b ∨ s7 = c) →
      s1 * s2 * s3 * s4 * s5 * s6 * s7 ≠ 1 := by
    intro s1 s2 s3 s4 s5 s6 s7 h1' h2' h3' h4' h5' h6' h7'
    have h27 : (s2 * s3) * (s4 * s5) * (s6 * s7) ∈ H :=
      H.mul_mem (H.mul_mem (h_step_even s2 s3 h2' h3') (h_step_even s4 s5 h4' h5')) (h_step_even s6 s7 h6' h7')
    rcases h1' with h1'' | h1'' | h1'' <;> rw [h1'']
    · have : a * s2 * s3 * s4 * s5 * s6 * s7 = a * ((s2 * s3) * (s4 * s5) * (s6 * s7)) := by group
      rw [this]; exact h_odd_ne_one _ h27
    · have : b * s2 * s3 * s4 * s5 * s6 * s7 = a * (x * ((s2 * s3) * (s4 * s5) * (s6 * s7))) := by rw [hb_ax]; group
      rw [this]; exact h_odd_ne_one _ (H.mul_mem hxH h27)
    · have : c * s2 * s3 * s4 * s5 * s6 * s7 = a * ((x * y) * ((s2 * s3) * (s4 * s5) * (s6 * s7))) := by rw [hc_axy]; group
      rw [this]; exact h_odd_ne_one _ (H.mul_mem (H.mul_mem hxH hyH) h27)
  have hx2 : x * x ≠ 1 := fun h => hcomm_ab (by
    have := congrArg (fun z => z * b * a) h; simp only [x] at this; inv_finish2 ha2 hb2 using this)
  have hy2 : y * y ≠ 1 := fun h => hcomm_bc (by
    have := congrArg (fun z => z * c * b) h; simp only [y] at this; inv_finish2 hb2 hc2 using this)
  have hxy2 : (x * y) * (x * y) ≠ 1 := fun h => hcomm_ac (by
    rw [hxy_eq_ac] at h
    have := congrArg (fun z => z * c * a) h; inv_finish2 ha2 hc2 using this)
  have hx_ne_y : x ≠ y := fun h => hno48 (Or.inl (by
    let u : Fin 4 → G := fun k => match k.val with | 0 => a | 1 => b | 2 => c | _ => b
    have hu1 : wordPrefix (by omega : 0 < 4) u 4 = 1 := by
      simp only [wordPrefix, u, one_mul]
      calc a * b * c * b = (b * c) * c * b := by rw [show a * b = b * c from h]
        _ = b * (c * c) * b := by group
        _ = 1 := by rw [hc2, mul_one, hb2]
    exact simpleCycle_of_word (by omega : 3 ≤ 4) u (by intro k; fin_cases k <;> simp [u, ha, hb, hc]) hu1 (by
      intro k d hd1 hd2
      have hd : d = 1 ∨ d = 2 := by omega
      rcases hd with rfl | rfl
      · fin_cases k <;> simp [subwordProd_1, u, ha1, hb1, hc1]
      · fin_cases k <;> simp only [subwordProd_2, u] <;> intro h'
        · exact hab (inv_eq_of_mul_right hb2 h')
        · exact hbc (inv_eq_of_mul_right hc2 h')
        · exact hbc (inv_eq_of_mul_left hc2 h')
        · exact hab (inv_eq_of_mul_left hb2 h'))))
  have hxy2_ne1 : x * y * y ≠ 1 := fun h => hno48 (Or.inl (by
    let u : Fin 4 → G := fun k => match k.val with | 0 => a | 1 => c | 2 => b | _ => c
    have hu1 : wordPrefix (by omega : 0 < 4) u 4 = 1 := by
      simp only [wordPrefix, u, one_mul]
      simpa only [hxy_eq_ac, y, mul_assoc] using h
    exact simpleCycle_of_word (by omega : 3 ≤ 4) u (by intro k; fin_cases k <;> simp [u, ha, hb, hc]) hu1 (by
      intro k d hd1 hd2
      have hd : d = 1 ∨ d = 2 := by omega
      rcases hd with rfl | rfl
      · fin_cases k <;> simp [subwordProd_1, u, ha1, hb1, hc1]
      · fin_cases k <;> simp only [subwordProd_2, u] <;> intro h'
        · exact hac (inv_eq_of_mul_right hc2 h')
        · exact hbc (inv_eq_of_mul_left hc2 h')
        · exact hbc (inv_eq_of_mul_right hc2 h')
        · exact hac (inv_eq_of_mul_left hc2 h'))))
  have hx2y_ne1 : x * x * y ≠ 1 := fun h => hno48 (Or.inl (by
    let u : Fin 4 → G := fun k => match k.val with | 0 => a | 1 => b | 2 => a | _ => c
    have hu1 : wordPrefix (by omega : 0 < 4) u 4 = 1 := by
      simp only [wordPrefix, u, one_mul]
      simpa only [mul_assoc, hxy_eq_ac, x] using h
    exact simpleCycle_of_word (by omega : 3 ≤ 4) u (by intro k; fin_cases k <;> simp [u, ha, hb, hc]) hu1 (by
      intro k d hd1 hd2
      have hd : d = 1 ∨ d = 2 := by omega
      rcases hd with rfl | rfl
      · fin_cases k <;> simp [subwordProd_1, u, ha1, hb1, hc1]
      · fin_cases k <;> simp only [subwordProd_2, u] <;> intro h'
        · exact hab (inv_eq_of_mul_right hb2 h')
        · exact hab (inv_eq_of_mul_left hb2 h')
        · exact hac (inv_eq_of_mul_right hc2 h')
        · exact hac (inv_eq_of_mul_left hc2 h'))))
  have hx3_ne1 : x * x * x ≠ 1 := fun h =>
    hno48 (cayley_inv_c4_or_c8_of_cube_rel ha hb hc hab hac hbc ha2 hb2 hc2 hgd (by simpa [x, mul_assoc] using h))
  have hx_ne_y2 : x ≠ y * y := fun h => hno48 (by
    have hxy' : a * b = b * c * b * c := by simpa [x, y, mul_assoc] using h
    have hrel : c * b * a * b * c * b = 1 := by
      calc c * b * a * b * c * b = c * b * (a * b) * c * b := by group
        _ = c * b * (b * c * b * c) * c * b := by rw [hxy']
        _ = c * (b * b) * c * b * (c * c) * b := by group
        _ = c * 1 * c * b * 1 * b := by rw [hb2, hc2]
        _ = (c * c) * (b * b) := by group
        _ = 1 := by rw [hc2, hb2, mul_one]
    exact cayley_inv_c4_or_c8_of_dihedral_rel hc hb ha hbc.symm hac.symm hab.symm hc2 hb2 ha2 hrel)
  have hy_ne_x2 : y ≠ x * x := fun h => hno48 (by
    have hyx' : b * c = a * b * a * b := by simpa [x, y, mul_assoc] using h
    have hrel : a * b * c * b * a * b = 1 := by
      calc a * b * c * b * a * b = a * (b * c) * b * a * b := by group
        _ = a * (a * b * a * b) * b * a * b := by rw [hyx']
        _ = (a * a) * b * a * (b * b) * a * b := by group
        _ = 1 * b * a * 1 * a * b := by rw [ha2, hb2]
        _ = b * (a * a) * b := by group
        _ = 1 := by rw [ha2, mul_one, hb2]
    exact cayley_inv_c4_or_c8_of_dihedral_rel ha hb hc hab hac hbc ha2 hb2 hc2 hrel)
  have hx3y_ne1 : x * x * x * y ≠ 1 := fun h => hno48 (by
    have h1' : a * b * a * b * a * c = 1 := by simpa [mul_assoc, hxy_eq_ac, x] using h
    have hrel : b * a * c * a * b * a = 1 := by
      have h6' := congrArg (fun z => a * z * a) h1'
      have h7' : b * a * b * a * c * a = 1 := by inv_finish1 ha2 using h6'
      have h8' := congrArg (fun z => a * b * z * b * a) h7'
      inv_finish2 ha2 hb2 using h8'
    exact cayley_inv_c4_or_c8_of_dihedral_rel hb ha hc hab.symm hbc hac hb2 ha2 hc2 hrel)
  have hx3y2_ne1 : x * x * x * y * y ≠ 1 := fun h => hno48 (by
    have h1' : a * b * a * c * a * c = 1 := by
      have hre : x * x * x * y * y = x * (x * y) * (x * y) := by
        calc x * x * x * y * y = x * x * (x * y) * y := by group
          _ = x * x * (y * x) * y := by rw [hxy]
          _ = x * (x * y) * (x * y) := by group
      rw [hre, hxy_eq_ac] at h
      simpa [x, mul_assoc] using h
    have hrel : c * a * b * a * c * a = 1 := by
      have h2' := congrArg (fun z => c * z * c) h1'
      inv_finish1 hc2 using h2'
    exact cayley_inv_c4_or_c8_of_dihedral_rel hc ha hb hac.symm hbc.symm hab hc2 ha2 hb2 hrel)
  let w : Fin 16 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => a | 3 => b | 4 => a | 5 => b | 6 => c | 7 => a
    | 8 => c | 9 => a | 10 => b | 11 => a | 12 => b | 13 => c | 14 => b | _ => c
  have hwS : ∀ i : Fin 16, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hc]
  have hw_mem : ∀ i : Fin 16, w i = a ∨ w i = b ∨ w i = c := by
    intro i; fin_cases i <;> simp [w]
  have hxinvH : x⁻¹ ∈ H := H.inv_mem hxH
  have hyinvH : y⁻¹ ∈ H := H.inv_mem hyH
  have hxy_inv : x * y⁻¹ = y⁻¹ * x := hH_comm x hxH y⁻¹ hyinvH
  have hba_x : b * a = x⁻¹ := hxinv.symm
  have hcb_y : c * b = y⁻¹ := hyinv.symm
  have hca_xy : c * a = y⁻¹ * x⁻¹ := by
    rw [← mul_inv_rev, hxy_eq_ac, mul_inv_rev,
      inv_eq_self_of_mul_self_eq_one ha2, inv_eq_self_of_mul_self_eq_one hc2]
  have hw1 : wordPrefix (by omega : 0 < 16) w 16 = 1 := by
    simp only [wordPrefix, w, one_mul]
    calc a * b * a * b * a * b * c * a * c * a * b * a * b * c * b * c
        = x * x * x * (c * a) * (c * a) * (b * a) * y * y := by simp only [x, y]; group
      _ = x * x * x * (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) * x⁻¹ * y * y := by rw [hca_xy, hba_x]
      _ = x * x * (x * y⁻¹) * x⁻¹ * y⁻¹ * x⁻¹ * x⁻¹ * y * y := by group
      _ = x * x * (y⁻¹ * x) * x⁻¹ * y⁻¹ * x⁻¹ * x⁻¹ * y * y := by rw [hxy_inv]
      _ = x * (x * y⁻¹) * y⁻¹ * x⁻¹ * x⁻¹ * y * y := by group
      _ = x * (y⁻¹ * x) * y⁻¹ * x⁻¹ * x⁻¹ * y * y := by rw [hxy_inv]
      _ = (x * y⁻¹) * (x * y⁻¹) * x⁻¹ * x⁻¹ * y * y := by group
      _ = (y⁻¹ * x) * (y⁻¹ * x) * x⁻¹ * x⁻¹ * y * y := by rw [hxy_inv]
      _ = y⁻¹ * (x * y⁻¹) * (x * x⁻¹) * x⁻¹ * y * y := by group
      _ = y⁻¹ * (y⁻¹ * x) * 1 * x⁻¹ * y * y := by rw [hxy_inv, mul_inv_cancel]
      _ = 1 := by group
  apply hno
  exact word_len16_has_c4_or_c8_or_c16 w hwS hw1 (by
    intro i d hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1, hc1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hac (inv_eq_of_mul_left hc2 h)
      · exact hac (inv_eq_of_mul_right hc2 h)
      · exact hac (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hac (inv_eq_of_mul_left hc2 h)
    · rw [subwordProd_3]; exact h_odd3 _ _ _ (hw_mem _) (hw_mem _) (hw_mem _)
    · rw [subwordProd_5]; exact h_odd5 _ _ _ _ _ (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _)
    · fin_cases i <;> simp only [subwordProd_6, w] <;> intro h
      · exact hx3_ne1 (by simpa [x, mul_assoc] using h)
      · exact hy_ne_x2 (by
          have h1' : x⁻¹ * x⁻¹ * y = 1 := by
            calc x⁻¹ * x⁻¹ * y = (b * a) * (b * a) * (b * c) := by rw [hba_x]
              _ = b * a * b * a * b * c := by group
              _ = 1 := h
          have := congrArg (fun z => x * x * z) h1'
          simpa [mul_assoc] using this)
      · exact hx_ne_y (by
          have h1' : x * x * (y⁻¹ * x⁻¹) = 1 := by
            calc x * x * (y⁻¹ * x⁻¹) = (a * b) * (a * b) * (c * a) := by rw [hca_xy]
              _ = a * b * a * b * c * a := by group
              _ = 1 := h
          have h2' : x * y⁻¹ = 1 := by
            calc x * y⁻¹ = x * (x * x⁻¹) * y⁻¹ := by simp
              _ = x * x * (x⁻¹ * y⁻¹) := by group
              _ = x * x * (y⁻¹ * x⁻¹) := by rw [hH_comm x⁻¹ hxinvH y⁻¹ hyinvH]
              _ = 1 := h1'
          exact eq_of_mul_inv_eq_one h2')
      · exact hy2 (by
          calc y * y = (x⁻¹ * x) * (y * y) := by simp
            _ = x⁻¹ * (x * y) * y := by group
            _ = x⁻¹ * (y * x) * y := by rw [hxy]
            _ = x⁻¹ * y * (x * y) := by group
            _ = (b * a) * (b * c) * (a * c) := by rw [hba_x, hxy_eq_ac]
            _ = b * a * b * c * a * c := by group
            _ = 1 := h)
      · exact hxy2_ne1 (by
          have h1' : x * (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) = 1 := by
            calc x * (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) = (a * b) * (c * a) * (c * a) := by rw [hca_xy]
              _ = a * b * c * a * c * a := by group
              _ = 1 := h
          have h2' : (x * y * y)⁻¹ = 1 := by
            calc (x * y * y)⁻¹ = y⁻¹ * y⁻¹ * x⁻¹ := by group
              _ = y⁻¹ * (x * x⁻¹) * y⁻¹ * x⁻¹ := by group
              _ = (y⁻¹ * x) * x⁻¹ * y⁻¹ * x⁻¹ := by group
              _ = (x * y⁻¹) * x⁻¹ * y⁻¹ * x⁻¹ := by rw [hxy_inv]
              _ = x * (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) := by group
              _ = 1 := h1'
          exact inv_eq_one.mp h2')
      · exact hxy2 (by
          calc (x * y) * (x * y) = (y * x) * (x * y) := by rw [hxy]
            _ = y * (x * (x * y)) := by group
            _ = y * ((x * y) * x) := by rw [hH_comm x hxH (x * y) (H.mul_mem hxH hyH)]
            _ = y * (x * y) * x := by group
            _ = (b * c) * (a * c) * (a * b) := by rw [hxy_eq_ac]
            _ = b * c * a * c * a * b := by group
            _ = 1 := h)
      · exact hx3y2_ne1 (by
          have h1' : (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) * x⁻¹ = 1 := by
            calc (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) * x⁻¹ = (c * a) * (c * a) * (b * a) := by rw [hca_xy, hba_x]
              _ = c * a * c * a * b * a := by group
              _ = 1 := h
          have h2' : (x * x * x * y * y)⁻¹ = 1 := by
            calc (x * x * x * y * y)⁻¹ = y⁻¹ * y⁻¹ * x⁻¹ * x⁻¹ * x⁻¹ := by group
              _ = y⁻¹ * (y⁻¹ * x⁻¹) * x⁻¹ * x⁻¹ := by group
              _ = y⁻¹ * (x⁻¹ * y⁻¹) * x⁻¹ * x⁻¹ := by rw [hH_comm y⁻¹ hyinvH x⁻¹ hxinvH]
              _ = (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) * x⁻¹ := by group
              _ = 1 := h1'
          exact inv_eq_one.mp h2')
      · exact hx3y_ne1 (by
          calc x * x * x * y = x * x * (x * y) := by group
            _ = (x * y) * (x * x) := by rw [hH_comm (x * x) (H.mul_mem hxH hxH) (x * y) (H.mul_mem hxH hyH)]
            _ = (x * y) * x * x := by group
            _ = (a * c) * (a * b) * (a * b) := by rw [hxy_eq_ac]
            _ = a * c * a * b * a * b := by group
            _ = 1 := h)
      · exact hx2 (by
          have h1' : (y⁻¹ * x⁻¹) * x⁻¹ * y = 1 := by
            calc (y⁻¹ * x⁻¹) * x⁻¹ * y = (c * a) * (b * a) * (b * c) := by rw [hca_xy, hba_x]
              _ = c * a * b * a * b * c := by group
              _ = 1 := h
          have h2' : (x * x)⁻¹ = 1 := by
            calc (x * x)⁻¹ = x⁻¹ * x⁻¹ := by group
              _ = (y⁻¹ * y) * (x⁻¹ * x⁻¹) := by simp
              _ = y⁻¹ * (y * (x⁻¹ * x⁻¹)) := by group
              _ = y⁻¹ * ((x⁻¹ * x⁻¹) * y) := by rw [hH_comm y hyH (x⁻¹ * x⁻¹) (H.mul_mem hxinvH hxinvH)]
              _ = (y⁻¹ * x⁻¹) * x⁻¹ * y := by group
              _ = 1 := h1'
          exact inv_eq_one.mp h2')
      · exact hy_ne_x2 (by
          have h1' : x * x * y⁻¹ = 1 := by
            calc x * x * y⁻¹ = (a * b) * (a * b) * (c * b) := by rw [hcb_y]
              _ = a * b * a * b * c * b := by group
              _ = 1 := h
          exact (eq_of_mul_inv_eq_one h1').symm)
      · exact hx_ne_y2 (by
          have h1' : x⁻¹ * y * y = 1 := by
            calc x⁻¹ * y * y = (b * a) * (b * c) * (b * c) := by rw [hba_x]
              _ = b * a * b * c * b * c := by group
              _ = 1 := h
          exact eq_of_inv_mul_eq_one (by simpa [mul_assoc] using h1'))
      · exact hy2 (by
          have h1' : x * y⁻¹ * (y⁻¹ * x⁻¹) = 1 := by
            calc x * y⁻¹ * (y⁻¹ * x⁻¹) = (a * b) * (c * b) * (c * a) := by rw [hcb_y, hca_xy]
              _ = a * b * c * b * c * a := by group
              _ = 1 := h
          have h2' : (y * y)⁻¹ = 1 := by
            calc (y * y)⁻¹ = y⁻¹ * y⁻¹ := by group
              _ = (x * x⁻¹) * (y⁻¹ * y⁻¹) := by simp
              _ = x * (x⁻¹ * (y⁻¹ * y⁻¹)) := by group
              _ = x * ((y⁻¹ * y⁻¹) * x⁻¹) := by rw [hH_comm x⁻¹ hxinvH (y⁻¹ * y⁻¹) (H.mul_mem hyinvH hyinvH)]
              _ = x * y⁻¹ * (y⁻¹ * x⁻¹) := by group
              _ = 1 := h1'
          exact inv_eq_one.mp h2')
      · exact hxy2_ne1 (by
          calc x * y * y = (y * x) * y := by rw [hxy]
            _ = y * (x * y) := by group
            _ = y * (y * x) := by rw [hxy]
            _ = y * y * x := by group
            _ = (b * c) * (b * c) * (a * b) := by simp only [x, y]
            _ = b * c * b * c * a * b := by group
            _ = 1 := h)
      · exact hxy2 (by
          have h1' : y⁻¹ * (y⁻¹ * x⁻¹) * x⁻¹ = 1 := by
            calc y⁻¹ * (y⁻¹ * x⁻¹) * x⁻¹ = (c * b) * (c * a) * (b * a) := by rw [hcb_y, hca_xy, hba_x]
              _ = c * b * c * a * b * a := by group
              _ = 1 := h
          have h2' : ((x * y) * (x * y))⁻¹ = 1 := by
            calc ((x * y) * (x * y))⁻¹ = y⁻¹ * (x⁻¹ * y⁻¹) * x⁻¹ := by group
              _ = y⁻¹ * (y⁻¹ * x⁻¹) * x⁻¹ := by rw [hH_comm x⁻¹ hxinvH y⁻¹ hyinvH]
              _ = 1 := h1'
          exact inv_eq_one.mp h2')
      · exact hx2y_ne1 (by
          calc x * x * y = x * (x * y) := by group
            _ = x * (y * x) := by rw [hxy]
            _ = (x * y) * x := by group
            _ = (y * x) * x := by rw [hxy]
            _ = (b * c) * (a * b) * (a * b) := by simp only [x, y]
            _ = b * c * a * b * a * b := by group
            _ = 1 := h)
      · exact hx3y_ne1 (by
          have h1' : (y⁻¹ * x⁻¹) * x⁻¹ * x⁻¹ = 1 := by
            calc (y⁻¹ * x⁻¹) * x⁻¹ * x⁻¹ = (c * a) * (b * a) * (b * a) := by rw [hca_xy, hba_x]
              _ = c * a * b * a * b * a := by group
              _ = 1 := h
          have h2' : (x * x * x * y)⁻¹ = 1 := by
            calc (x * x * x * y)⁻¹ = (y⁻¹ * x⁻¹) * x⁻¹ * x⁻¹ := by group
              _ = 1 := h1'
          exact inv_eq_one.mp h2')
    · rw [subwordProd_7]; exact h_odd7 _ _ _ _ _ _ _ (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _) (hw_mem _))

set_option maxHeartbeats 800000 in
private theorem metabelian_three_involution_of_not_comm_ab_c {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hnc : c * a * b ≠ a * b * c) :
    HasPow2CycleLe16 (CayleyGraph G S h1 hsym) := by
  by_contra hno
  have hno48 : ∀ h : Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 4) ∨
                     Nonempty (SimpleCycle (CayleyGraph G S h1 hsym) 8), False := by
    intro h; rcases h with h4 | h8
    · exact hno (Or.inl h4)
    · exact hno (Or.inr (Or.inl h8))
  have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => h1 (h ▸ hb)
  have hc1 : c ≠ 1 := fun h => h1 (h ▸ hc)
  have hcomm_ab : a * b ≠ b * a := fun h =>
    hno48 (Or.inl (cayley_c4_of_commuting ha hb hab (by rwa [inv_eq_self_of_mul_self_eq_one hb2]) h))
  have hcomm_ac : a * c ≠ c * a := fun h =>
    hno48 (Or.inl (cayley_c4_of_commuting ha hc hac (by rwa [inv_eq_self_of_mul_self_eq_one hc2]) h))
  have haD : a ∉ derivedSubgroup G := fun h =>
    hno48 (metabelian_inv_of_mem_derived hmet ha hb hab ha2 hb2 h)
  have hbD : b ∉ derivedSubgroup G := fun h =>
    hno48 (metabelian_inv_of_mem_derived hmet hb ha hab.symm hb2 ha2 h)
  have hcD : c ∉ derivedSubgroup G := fun h =>
    hno48 (metabelian_inv_of_mem_derived hmet hc ha hac.symm hc2 ha2 h)
  have hgd : a * b * c ≠ c * b * a := fun h =>
    hno (gendih_three_involution_erdos_gyarfas ha hb hc hab hac hbc ha2 hb2 hc2 h)
  set qa : G ⧸ derivedSubgroup G := QuotientGroup.mk a
  set qb : G ⧸ derivedSubgroup G := QuotientGroup.mk b
  set qc : G ⧸ derivedSubgroup G := QuotientGroup.mk c
  have hqa1 : qa ≠ 1 := fun h => haD (mem_derived_of_quot_eq_one h)
  have hqb1 : qb ≠ 1 := fun h => hbD (mem_derived_of_quot_eq_one h)
  have hqc1 : qc ≠ 1 := fun h => hcD (mem_derived_of_quot_eq_one h)
  have hqa2 : qa * qa = 1 := by
    have : ((a * a : G) : G ⧸ derivedSubgroup G) = 1 := by rw [ha2]; rfl
    simpa [qa] using this
  have hqb2 : qb * qb = 1 := by
    have : ((b * b : G) : G ⧸ derivedSubgroup G) = 1 := by rw [hb2]; rfl
    simpa [qb] using this
  have hqc2 : qc * qc = 1 := by
    have : ((c * c : G) : G ⧸ derivedSubgroup G) = 1 := by rw [hc2]; rfl
    simpa [qc] using this
  have hmk : ∀ x : G, x = 1 → (x : G ⧸ derivedSubgroup G) = 1 := fun x hx => by rw [hx]; rfl
  have hc_ne_ba3 : c ≠ b * a * b * a * b * a := by
    intro h
    apply hcomm_ac
    have hba6 : (b * a) * (b * a) * (b * a) * (b * a) * (b * a) * (b * a) = 1 := by
      simpa [h, mul_assoc] using hc2
    have hconj : a * (b * a * b * a * b * a) * a = b * a * b * a * b * a := by
      have hab3 : a * (b * a * b * a * b * a) * a = a * b * a * b * a * b := by
        calc a * (b * a * b * a * b * a) * a = a * b * a * b * a * b * (a * a) := by group
          _ = a * b * a * b * a * b := by rw [ha2, mul_one]
      rw [hab3]
      have := congrArg (fun z => a * b * a * b * a * b * z) hba6
      inv_finish2 ha2 hb2 using this.symm
    rw [← h] at hconj
    have := congrArg (· * a) hconj
    inv_finish1 ha2 using this
  let w : Fin 16 → G := fun i => match i.val with
    | 0 => a | 1 => b | 2 => a | 3 => b
    | 4 => c | 5 => a | 6 => b | 7 => c
    | 8 => b | 9 => a | 10 => b | 11 => a
    | 12 => c | 13 => b | 14 => a | _ => c
  have hwS : ∀ i : Fin 16, w i ∈ S := by
    intro i; fin_cases i <;> simp [w, ha, hb, hc]
  have hw1 : wordPrefix (by omega : 0 < 16) w 16 = 1 := by
    simp only [wordPrefix, w, one_mul]
    have huD : a * b * a * b ∈ derivedSubgroup G := by
      simpa [inv_eq_self_of_mul_self_eq_one ha2, inv_eq_self_of_mul_self_eq_one hb2, mul_assoc]
        using mem_derivedSubgroup_comm a b
    have hvD : c * (a * b) * c * (b * a) ∈ derivedSubgroup G := by
      simpa [inv_eq_self_of_mul_self_eq_one hc2, inv_eq_self_of_mul_self_eq_one ha2,
        inv_eq_self_of_mul_self_eq_one hb2, mul_inv_rev, mul_assoc]
        using mem_derivedSubgroup_comm c (a * b)
    have huv := hmet _ huD _ hvD
    have hu_inv : (a * b * a * b)⁻¹ = b * a * b * a := by
      simp [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2, inv_eq_self_of_mul_self_eq_one hb2, mul_assoc]
    have hv_inv : (c * (a * b) * c * (b * a))⁻¹ = a * b * c * b * a * c := by
      simp [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2, inv_eq_self_of_mul_self_eq_one hb2,
        inv_eq_self_of_mul_self_eq_one hc2, mul_assoc]
    have hprod1 : (a * b * a * b) * (c * (a * b) * c * (b * a)) * (a * b * a * b)⁻¹ *
        (c * (a * b) * c * (b * a))⁻¹ = 1 := by
      calc (a * b * a * b) * (c * (a * b) * c * (b * a)) * (a * b * a * b)⁻¹ *
            (c * (a * b) * c * (b * a))⁻¹
          = ((a * b * a * b) * (c * (a * b) * c * (b * a))) *
            ((c * (a * b) * c * (b * a)) * (a * b * a * b))⁻¹ := by group
        _ = 1 := by rw [huv, mul_inv_cancel]
    rw [hu_inv, hv_inv] at hprod1
    have hsimp : (a * b * a * b) * (c * (a * b) * c * (b * a)) * (b * a * b * a) * (a * b * c * b * a * c)
        = a * b * a * b * c * a * b * c * b * a * b * a * c * b * a * c := by
      calc (a * b * a * b) * (c * (a * b) * c * (b * a)) * (b * a * b * a) * (a * b * c * b * a * c)
          = a * b * a * b * c * a * b * c * b * a * b * a * b * (a * a) * b * c * b * a * c := by group
        _ = a * b * a * b * c * a * b * c * b * a * b * a * (b * b) * c * b * a * c := by rw [ha2]; group
        _ = a * b * a * b * c * a * b * c * b * a * b * a * c * b * a * c := by rw [hb2]; group
    rwa [hsimp] at hprod1
  apply hno
  exact word_len16_has_c4_or_c8_or_c16 w hwS hw1 (by
    intro i d hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · fin_cases i <;> simp [subwordProd_1, w, ha1, hb1, hc1]
    · fin_cases i <;> simp only [subwordProd_2, w] <;> intro h
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hac (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hbc (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hab (inv_eq_of_mul_right hb2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hac (inv_eq_of_mul_right hc2 h)
      · exact hbc (inv_eq_of_mul_left hc2 h)
      · exact hab (inv_eq_of_mul_left hb2 h)
      · exact hac (inv_eq_of_mul_right hc2 h)
      · exact hac (inv_eq_of_mul_left hc2 h)
    · fin_cases i <;> simp only [subwordProd_3, w] <;> intro h
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact ha1 (inv_conj_eq_one hb2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have := congrArg (fun z => a * z * a) h; inv_finish1 ha2 using this))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have := congrArg (fun z => c * z * c) h; inv_finish1 hc2 using this))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 h)
      · exact hc1 (inv_conj_eq_one hb2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
            inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv))
      · exact ha1 (inv_conj_eq_one hb2 h)
      · exact hb1 (inv_conj_eq_one ha2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          have h' : c * a * b = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have := congrArg (fun z => c * z * c) h'
          inv_finish1 hc2 using this))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          have h' : b * c * a = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have := congrArg (fun z => a * z * a) h'
          inv_finish1 ha2 using this))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
            inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv))
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          have h' : c * a * b = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have := congrArg (fun z => c * z * c) h'
          inv_finish1 hc2 using this))
      · exact hc1 (inv_conj_eq_one ha2 h)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have := congrArg (fun z => c * z * c) h; inv_finish1 hc2 using this))
    · fin_cases i <;> simp only [subwordProd_5, w] <;> intro h
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = (qa * qa) * (qb * qb) * qc := by rw [hqa2, hqb2]; simp
            _ = qa * qb * qa * qb * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = (qb * qb) * (qa * qa) * qc := by rw [hqa2, hqb2]; simp
            _ = qb * qa * qb * qc * qa := by ac_rfl
            _ = 1 := hq)
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = (qa * qa) * (qb * qb) * qc := by rw [hqa2, hqb2]; simp
            _ = qa * qb * qc * qa * qb := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qb * qb) * (qc * qc) * qa := by rw [hqb2, hqc2]; simp
            _ = qb * qc * qa * qb * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qc * qc) * (qb * qb) * qa := by rw [hqb2, hqc2]; simp
            _ = qc * qa * qb * qc * qb := by ac_rfl
            _ = 1 := hq)
      · exact hc1 (by
          have h1' := congrArg (fun z => b * a * z * a * b) h
          inv_finish2 ha2 hb2 using h1')
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have h1' := congrArg (fun z => b * z * b) h
          have h2' : c * b * a = 1 := by inv_finish1 hb2 using h1'
          have hinv := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
            inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv))
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = qc * (qb * qb) * (qa * qa) := by rw [hqa2, hqb2]; simp
            _ = qc * qb * qa * qb * qa := by ac_rfl
            _ = 1 := hq)
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = (qb * qb) * (qa * qa) * qc := by rw [hqa2, hqb2]; simp
            _ = qb * qa * qb * qa * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = (qa * qa) * (qb * qb) * qc := by rw [hqa2, hqb2]; simp
            _ = qa * qb * qa * qc * qb := by ac_rfl
            _ = 1 := hq)
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = (qb * qb) * (qa * qa) * qc := by rw [hqa2, hqb2]; simp
            _ = qb * qa * qc * qb * qa := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qa * qa) * (qc * qc) * qb := by rw [hqa2, hqc2]; simp
            _ = qa * qc * qb * qa * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qc * qc) * (qa * qa) * qb := by rw [hqa2, hqc2]; simp
            _ = qc * qb * qa * qc * qa := by ac_rfl
            _ = 1 := hq)
      · exact hc1 (by
          have h1' := congrArg (fun z => a * b * z * b * a) h
          inv_finish2 ha2 hb2 using h1')
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have h1' := congrArg (fun z => a * z * a) h
          have h2' : c * a * b = 1 := by inv_finish1 ha2 using h1'
          have := congrArg (fun z => c * z * c) h2'
          inv_finish1 hc2 using this))
      · exact hqc1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qc = qc * (qa * qa) * (qb * qb) := by rw [hqa2, hqb2]; simp
            _ = qc * qa * qb * qa * qb := by ac_rfl
            _ = 1 := hq)
    · fin_cases i <;> simp only [subwordProd_6, w] <;> intro h
      · exact hno48 (Or.inl (by
          have h4 : b * a * b * c = 1 := by
            have := congrArg (fun z => a * z * a) h; inv_finish1 ha2 using this
          let u : Fin 4 → G := fun k => match k.val with | 0 => b | 1 => a | 2 => b | _ => c
          have hu1 : wordPrefix (by omega : 0 < 4) u 4 = 1 := by simpa [wordPrefix, u, mul_assoc] using h4
          exact simpleCycle_of_word (by omega : 3 ≤ 4) u (by intro k; fin_cases k <;> simp [u, ha, hb, hc]) hu1 (by
            intro k d' hd1 hd2
            have hd' : d' = 1 ∨ d' = 2 := by omega
            rcases hd' with rfl | rfl
            · fin_cases k <;> simp [subwordProd_1, u, ha1, hb1, hc1]
            · fin_cases k <;> simp only [subwordProd_2, u] <;> intro h'
              · exact hab (inv_eq_of_mul_left hb2 h')
              · exact hab (inv_eq_of_mul_right hb2 h')
              · exact hbc (inv_eq_of_mul_right hc2 h')
              · exact hbc (inv_eq_of_mul_left hc2 h'))))
      · exact hbc (by
          have h1' := congrArg (fun z => a * b * z * b * a) h
          have h2' : b * c = 1 := by inv_finish2 ha2 hb2 using h1'
          have := congrArg (· * c) h2'; inv_finish1 hc2 using this)
      · exact hgd (by
          have := congrArg (fun z => z * c * b * a) h
          inv_finish3 ha2 hb2 hc2 using this)
      · exact hab (by
          have h1' := congrArg (fun z => c * b * z * b * c) h
          have h2' : a * b = 1 := by inv_finish2 hb2 hc2 using h1'
          have := congrArg (· * b) h2'; inv_finish1 hb2 using this)
      · -- 4: cabcba = 1 => c * a * b = a * b * c (contradicts hnc!)
        exact hnc (by
          have := congrArg (fun z => z * a * b * c) h
          inv_finish3 ha2 hb2 hc2 using this)
      · exact hno48 (cayley_inv_c4_or_c8_of_dihedral_rel ha hb hc hab hac hbc ha2 hb2 hc2 h)
      · exact hno48 (cayley_inv_c4_or_c8_of_dihedral_rel ha hb hc hab hac hbc ha2 hb2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          have h1' : a * b * a * b * c * b = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have h2' := congrArg (fun z => b * a * z * a * b) h1'
          inv_finish2 ha2 hb2 using h2'))
      · exact hcomm_ab (by
          have h1' := congrArg (fun z => c * z * c) h
          have h2' : b * a * b * a = 1 := by inv_finish1 hc2 using h1'
          have := congrArg (fun z => z * a * b) h2'
          inv_finish2 ha2 hb2 using this.symm)
      · exact hno48 (Or.inl (by
          have h4 : a * b * a * c = 1 := by
            have := congrArg (fun z => b * z * b) h; inv_finish1 hb2 using this
          let u : Fin 4 → G := fun k => match k.val with | 0 => a | 1 => b | 2 => a | _ => c
          have hu1 : wordPrefix (by omega : 0 < 4) u 4 = 1 := by simpa [wordPrefix, u, mul_assoc] using h4
          exact simpleCycle_of_word (by omega : 3 ≤ 4) u (by intro k; fin_cases k <;> simp [u, ha, hb, hc]) hu1 (by
            intro k d' hd1 hd2
            have hd' : d' = 1 ∨ d' = 2 := by omega
            rcases hd' with rfl | rfl
            · fin_cases k <;> simp [subwordProd_1, u, ha1, hb1, hc1]
            · fin_cases k <;> simp only [subwordProd_2, u] <;> intro h'
              · exact hab (inv_eq_of_mul_right hb2 h')
              · exact hab (inv_eq_of_mul_left hb2 h')
              · exact hac (inv_eq_of_mul_right hc2 h')
              · exact hac (inv_eq_of_mul_left hc2 h'))))
      · exact hac (by
          have h1' := congrArg (fun z => b * a * z * a * b) h
          have h2' : a * c = 1 := by inv_finish2 ha2 hb2 using h1'
          have := congrArg (· * c) h2'; inv_finish1 hc2 using this)
      · exact hno (gendih_three_involution_erdos_gyarfas hb ha hc hab.symm hbc hac hb2 ha2 hc2 (by
          have := congrArg (fun z => z * c * a * b) h
          inv_finish3 ha2 hb2 hc2 using this))
      · exact hab (by
          have h1' := congrArg (fun z => c * a * z * a * c) h
          have h2' : b * a = 1 := by inv_finish2 ha2 hc2 using h1'
          have := congrArg (· * a) h2'; inv_finish1 ha2 using this.symm)
      · -- 12: cbacab = 1 => c * b * a = b * a * c => c * a * b = a * b * c (contradicts hnc!)
        exact hnc (by
          have hinv := congrArg (·⁻¹) h
          have h1' : b * a * c * a * b * c = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have := congrArg (fun z => c * a * b * z) h1'
          inv_finish3 ha2 hb2 hc2 using this.symm)
      · exact hno48 (cayley_inv_c4_or_c8_of_dihedral_rel hb ha hc hab.symm hbc hac hb2 ha2 hc2 h)
      · exact hno48 (cayley_inv_c4_or_c8_of_dihedral_rel hb ha hc hab.symm hbc hac hb2 ha2 hc2 (by
          have hinv := congrArg (·⁻¹) h
          have h1' : b * a * b * a * c * a = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have h2' := congrArg (fun z => a * b * z * b * a) h1'
          inv_finish2 ha2 hb2 using h2'))
      · exact hcomm_ab (by
          have h1' := congrArg (fun z => c * z * c) h
          have h2' : a * b * a * b = 1 := by inv_finish1 hc2 using h1'
          have := congrArg (fun z => z * b * a) h2'
          inv_finish2 ha2 hb2 using this)
    · fin_cases i <;> simp only [subwordProd_7, w] <;> intro h
      · exact hc_ne_ba3 (by
          have := congrArg (fun z => b * a * b * a * z * b * a) h
          inv_finish2 ha2 hb2 using this)
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qa * qa) * (qc * qc) * (qb * qb) * qb := by rw [hqa2, hqb2, hqc2]; simp
            _ = qb * qa * qb * qc * qa * qb * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qa * qa) * (qc * qc) * (qb * qb) * qb := by rw [hqa2, hqb2, hqc2]; simp
            _ = qa * qb * qc * qa * qb * qc * qb := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qa * qa) * (qc * qc) * (qb * qb) * qb := by rw [hqa2, hqb2, hqc2]; simp
            _ = qb * qc * qa * qb * qc * qb * qa := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qa * qa) * (qc * qc) * (qb * qb) * qb := by rw [hqa2, hqb2, hqc2]; simp
            _ = qc * qa * qb * qc * qb * qa * qb := by ac_rfl
            _ = 1 := hq)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have h1' := congrArg (fun z => b * a * z * a * b) h
          have h2' : c * b * a = 1 := by inv_finish2 ha2 hb2 using h1'
          have hinv := congrArg (·⁻¹) h2'
          simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
            inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv))
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qa * qa) * (qc * qc) * (qb * qb) * qb := by rw [hqa2, hqb2, hqc2]; simp
            _ = qb * qc * qb * qa * qb * qa * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqb1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qb = (qa * qa) * (qc * qc) * (qb * qb) * qb := by rw [hqa2, hqb2, hqc2]; simp
            _ = qc * qb * qa * qb * qa * qc * qb := by ac_rfl
            _ = 1 := hq)
      · exact hc_ne_ba3 (by
          have hinv := congrArg (·⁻¹) h
          have h1' : a * b * c * a * b * a * b = 1 := by
            simpa [mul_inv_rev, inv_eq_self_of_mul_self_eq_one ha2,
              inv_eq_self_of_mul_self_eq_one hb2, inv_eq_self_of_mul_self_eq_one hc2, mul_assoc] using hinv
          have := congrArg (fun z => b * a * z * b * a * b * a) h1'
          inv_finish2 ha2 hb2 using this)
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qb * qb) * (qc * qc) * (qa * qa) * qa := by rw [hqa2, hqb2, hqc2]; simp
            _ = qa * qb * qa * qc * qb * qa * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qb * qb) * (qc * qc) * (qa * qa) * qa := by rw [hqa2, hqb2, hqc2]; simp
            _ = qb * qa * qc * qb * qa * qc * qa := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qb * qb) * (qc * qc) * (qa * qa) * qa := by rw [hqa2, hqb2, hqc2]; simp
            _ = qa * qc * qb * qa * qc * qa * qb := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qb * qb) * (qc * qc) * (qa * qa) * qa := by rw [hqa2, hqb2, hqc2]; simp
            _ = qc * qb * qa * qc * qa * qb * qa := by ac_rfl
            _ = 1 := hq)
      · exact hcomm_ab (inv_comm_of_abc_eq_one ha2 hb2 hc2 (by
          have h1' := congrArg (fun z => a * b * z * b * a) h
          have h2' : c * a * b = 1 := by inv_finish2 ha2 hb2 using h1'
          have := congrArg (fun z => c * z * c) h2'
          inv_finish1 hc2 using this))
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qb * qb) * (qc * qc) * (qa * qa) * qa := by rw [hqa2, hqb2, hqc2]; simp
            _ = qa * qc * qa * qb * qa * qb * qc := by ac_rfl
            _ = 1 := hq)
      · exact hqa1 (by
          have hq := hmk _ h; simp only [QuotientGroup.mk_mul] at hq
          calc qa = (qb * qb) * (qc * qc) * (qa * qa) * qa := by rw [hqa2, hqb2, hqc2]; simp
            _ = qc * qa * qb * qa * qb * qc * qa := by ac_rfl
            _ = 1 := hq))

/-- Theorem 20 (MASTER THEOREM 2 — Complete Girth-Free 3-Involution Metabelian Closure):
For ANY metabelian group `G` (finite or infinite, arbitrary girth) and ANY symmetric
`S ⊆ G \ {1}` containing three distinct involutions `a, b, c ∈ S`,
`Cay(G, S)` contains a simple cycle of length `4`, `8`, or `16`. -/
theorem metabelian_three_involution_erdos_gyarfas {G : Type*} [Group G] (hmet : IsMetabelian G)
    {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) :
    HasPow2CycleLe16 (CayleyGraph G S h1 hsym) := by
  by_cases h1' : c * a * b = a * b * c
  · by_cases h2' : a * b * c = b * c * a
    · rcases cayley_inv_c4_or_c8_of_double_comm ha hb hc hab hbc ha2 hb2 hc2 h1' h2' with h4 | h8
      · exact Or.inl h4
      · exact Or.inr (Or.inl h8)
    · exact metabelian_three_involution_of_not_comm_ab_c hmet hb hc ha hbc hab.symm hac.symm
        hb2 hc2 ha2 h2'
  · exact metabelian_three_involution_of_not_comm_ab_c hmet ha hb hc hab hac hbc ha2 hb2 hc2 h1'

/-! ### 7. Part C: Unified Degree-≥-5 Metabelian Closure -/

/-- Theorem 21 (MASTER COROLLARY — All Degree-≥-5 Metabelian Cayley Graphs):
For ANY metabelian group `G` (finite or infinite, arbitrary girth) and ANY symmetric
`S ⊆ G \ {1}` containing a 5-element subset `T ⊆ S`, `Cay(G, S)` contains `C₄`, `C₈`, or `C₁₆`. -/
theorem metabelian_deg_ge_5_erdos_gyarfas {G : Type*} [Group G] [DecidableEq G]
    (hmet : IsMetabelian G) {S : Set G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {T : Finset G} (hTS : ∀ x ∈ T, x ∈ S) (hcard : 5 ≤ T.card) :
    HasPow2CycleLe16 (CayleyGraph G S h1 hsym) := by
  let invs := T.filter (fun s => s * s = 1)
  let noninvs := T.filter (fun s => s * s ≠ 1)
  have hsum : invs.card + noninvs.card = T.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [invs, noninvs, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  by_cases hinv3 : 3 ≤ invs.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < invs.card)
    have hcard_er : 0 < ((invs.erase a).erase b).card := by
      have h1' : (invs.erase a).card = invs.card - 1 := Finset.card_erase_of_mem ha
      have hb' : b ∈ invs.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have h2' : ((invs.erase a).erase b).card = (invs.erase a).card - 1 := Finset.card_erase_of_mem hb'
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_er
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    have ha_f := Finset.mem_filter.mp ha
    have hb_f := Finset.mem_filter.mp hb
    have hc_f := Finset.mem_filter.mp hc.2.2
    exact metabelian_three_involution_erdos_gyarfas hmet
      (hTS a ha_f.1) (hTS b hb_f.1) (hTS c hc_f.1)
      hab hc.2.1.symm hc.1.symm ha_f.2 hb_f.2 hc_f.2
  · have hnon3 : 3 ≤ noninvs.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < noninvs.card)
    have hcard_er : 0 < ((noninvs.erase a).erase b).card := by
      have h1' : (noninvs.erase a).card = noninvs.card - 1 := Finset.card_erase_of_mem ha
      have hb' : b ∈ noninvs.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have h2' : ((noninvs.erase a).erase b).card = (noninvs.erase a).card - 1 := Finset.card_erase_of_mem hb'
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_er
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    have ha_f := Finset.mem_filter.mp ha
    have hb_f := Finset.mem_filter.mp hb
    have hc_f := Finset.mem_filter.mp hc.2.2
    by_cases hinv : a = b⁻¹
    · have hac_inv : a ≠ c⁻¹ := fun h2 => hc.1.symm (inv_injective (hinv.symm.trans h2))
      exact metabelian_type0_erdos_gyarfas hmet
        (hTS a ha_f.1) (hTS c hc_f.1) ha_f.2 hc_f.2 hc.2.1.symm hac_inv
    · exact metabelian_type0_erdos_gyarfas hmet
        (hTS a ha_f.1) (hTS b hb_f.1) ha_f.2 hb_f.2 hab hinv

end E64Wave10Agent9
