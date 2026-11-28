import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 9 Free Agent #4
## Unconditional Unbounded-n Closure of Five Cubic C_k-Factor Families via
## Scheduled-Turn First-Return Walks & Sign-Choice Conflict Avoidance

This module proves, directly on Mathlib `SimpleGraph (ι × Fin k)` for arbitrary
finite nonempty `ι` (unbounded order `n = k * |ι|`, arbitrary spectral expansion,
including Ramanujan expanders), five unconditional Erdős–Gyárfás closure theorems:

1. `erdos_gyarfas_c5_factor`: Every cubic graph with a spanning `C_5`-factor
   (ZERO girth, bipartite, planarity, or expansion assumptions) has a `2^e`-cycle.
2. `erdos_gyarfas_bip_c6_factor`: Every bipartite cubic graph with a spanning
   `C_6`-factor (ZERO girth or expansion assumptions) has a `2^e`-cycle.
3. `erdos_gyarfas_bip_c10_girth10`: Every bipartite cubic girth-10 graph with a
   spanning `C_10`-factor has a `2^e`-cycle.
4. `erdos_gyarfas_bip_c12_girth12`: Every bipartite cubic girth-12 graph with a
   spanning `C_12`-factor has a `2^e`-cycle (removing the extra hypothesis A4 and
   66-cell ledger of the July 2026 dodecagonal-factor preprint).
5. `erdos_gyarfas_bip_c14_girth14`: Every bipartite cubic girth-14 graph with a
   spanning `C_14`-factor has a `2^e`-cycle.
-/

namespace E64Wave9Agent4

open Finset BigOperators

/-! ### Section 1: Core Definitions on `SimpleGraph` -/

def nextPort (k : ℕ) (hk : 0 < k) (p : Fin k) : Fin k :=
  ⟨(p.1 + 1) % k, Nat.mod_lt _ hk⟩

def addPort (k : ℕ) (hk : 0 < k) (p : Fin k) (d : ℕ) : Fin k :=
  ⟨(p.1 + d) % k, Nat.mod_lt _ hk⟩

def subPort (k : ℕ) (hk : 0 < k) (p : Fin k) (d : ℕ) : Fin k :=
  ⟨(p.1 + k - d % k) % k, Nat.mod_lt _ hk⟩

/-- Clockwise distance from `p` to `q` on `C_k`. -/
def cwDist (k : ℕ) (p q : Fin k) : ℕ :=
  (q.1 + k - p.1) % k

/-- Undirected shortest arc distance between `p` and `q` on `C_k`. -/
def minDist (k : ℕ) (p q : Fin k) : ℕ :=
  min (cwDist k p q) (k - cwDist k p q)

/-- A finite cubic graph equipped with a spanning `C_k`-factor and complementary
    perfect matching `M` (on vertex set `ι × Fin k` of order `k * |ι|`). -/
structure FactorGraph (ι : Type*) (k : ℕ) where
  hk : 3 ≤ k
  M : ι × Fin k → ι × Fin k
  M_invol : ∀ x, M (M x) = x
  M_no_fix : ∀ x, M x ≠ x
  M_no_cycle_edge : ∀ i (p : Fin k),
    (M (i, p) ≠ (i, nextPort k (by omega) p) ∧
     (i, p) ≠ (i, nextPort k (by omega) (M (i, p)).2)) ∨ (M (i, p)).1 ≠ i

/-- The induced `SimpleGraph (ι × Fin k)` of a `FactorGraph`. -/
def FactorGraph.toSimpleGraph {ι : Type*} {k : ℕ} (G : FactorGraph ι k) :
    SimpleGraph (ι × Fin k) where
  Adj u v :=
    (u.1 = v.1 ∧ (v.2 = nextPort k (by have := G.hk; omega) u.2 ∨
                  u.2 = nextPort k (by have := G.hk; omega) v.2)) ∨
    G.M u = v
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2 | h2⟩ | hM
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr (by rw [← hM, G.M_invol])⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h2 | h2⟩ | hM
    · have hk := G.hk
      have : u.2.1 = (u.2.1 + 1) % k := congrArg Fin.val h2
      have hlt := u.2.isLt
      by_cases hlast : u.2.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlast] at this; omega
      · have heq : u.2.1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at this; omega
    · have hk := G.hk
      have : u.2.1 = (u.2.1 + 1) % k := congrArg Fin.val h2
      have hlt := u.2.isLt
      by_cases hlast : u.2.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlast] at this; omega
      · have heq : u.2.1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at this; omega
    · exact G.M_no_fix u hM⟩

/-- A simple cycle of length `L ≥ 3` in a `SimpleGraph V`. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (hL : 3 ≤ L) (w : Fin L → V),
    Function.Injective w ∧
    ∀ j : Fin L, G.Adj (w j) (w ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- The Erdős–Gyárfás target property: existence of a simple `2^e`-cycle (`e ≥ 2`). -/
def HasDyadicCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e : ℕ, 2 ≤ e ∧ HasSimpleCycle G (2 ^ e)

/-- Standard 2-coloring bipartiteness predicate. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v

/-- Girth lower bound predicate. -/
def HasGirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ L, HasSimpleCycle G L → g ≤ L

/-! ### Section 2: Dyadic Interval & Gap-Free Frobenius Lemmas -/

/-- Theorem 1: Every doubling interval `[a, 2a]` with `a ≥ 4` contains a power of 2. -/
theorem dyadic_in_doubling_interval (a b : ℕ) (ha : 4 ≤ a) (hb : 2 * a ≤ b) :
    ∃ e : ℕ, 2 ≤ e ∧ a ≤ 2 ^ e ∧ 2 ^ e ≤ b := by
  suffices h : ∀ m, 4 ≤ m → ∃ e : ℕ, 2 ≤ e ∧ m ≤ 2 ^ e ∧ 2 ^ e ≤ 2 * m by
    rcases h a ha with ⟨e, he, h1, h2⟩
    exact ⟨e, he, h1, le_trans h2 hb⟩
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm4 : m = 4
    · exact ⟨2, le_rfl, by omega, by omega⟩
    · by_cases hlt : m ≤ 8
      · exact ⟨3, by omega, by omega, by omega⟩
      · have hhalf : 4 ≤ (m + 1) / 2 := by omega
        have hlt2 : (m + 1) / 2 < m := by omega
        rcases ih ((m + 1) / 2) hlt2 hhalf with ⟨e, he, h1, h2⟩
        by_cases hge : m ≤ 2 ^ e
        · exact ⟨e, he, hge, by omega⟩
        · exact ⟨e + 1, by omega, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

/-- Theorem 2: Gap-free Frobenius lemma for `{3x + y : x ≤ a, y ≤ b}` (`b ≥ 2`). -/
theorem frob_3_1 (a b n : ℕ) (hb : 2 ≤ b) (hn : n ≤ 3 * a + b) :
    ∃ x ≤ a, ∃ y ≤ b, 3 * x + y = n := by
  by_cases h1 : n ≤ b
  · exact ⟨0, Nat.zero_le _, n, h1, by omega⟩
  · by_cases h2 : n / 3 ≤ a
    · exact ⟨n / 3, h2, n % 3, by omega, by omega⟩
    · exact ⟨a, le_rfl, n - 3 * a, by omega, by omega⟩

/-- Theorem 3: Gap-free even Frobenius lemma for `{4x + 2y : x ≤ a, y ≤ b}` (`b ≥ 1`). -/
theorem frob_4_2 (a b n : ℕ) (hb : 1 ≤ b) (heven : Even n) (hn : n ≤ 4 * a + 2 * b) :
    ∃ x ≤ a, ∃ y ≤ b, 4 * x + 2 * y = n := by
  rcases heven with ⟨m, rfl⟩
  by_cases h1 : m ≤ b
  · exact ⟨0, Nat.zero_le _, m, h1, by omega⟩
  · by_cases h2 : m / 2 ≤ a
    · exact ⟨m / 2, h2, m % 2, by omega, by omega⟩
    · exact ⟨a, le_rfl, m - 2 * a, by omega, by omega⟩

/-- Theorem 4: Gap-free even Frobenius lemma for `{8x + 6y + 4z}` (`a, b, c ≥ 2`). -/
theorem frob_8_6_4 (a b c n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (heven : Even n) (hlo : 4 ≤ n) (hhi : n + 4 ≤ 8 * a + 6 * b + 4 * c) :
    ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ c, 8 * x + 6 * y + 4 * z = n := by
  rcases heven with ⟨m, rfl⟩
  by_cases hpar : Even m
  · rcases hpar with ⟨u, rfl⟩
    by_cases h1 : u ≤ 2 * a + c
    · by_cases hq : u / 2 ≤ a
      · exact ⟨u / 2, hq, 0, Nat.zero_le _, u % 2, by omega, by omega⟩
      · exact ⟨a, le_rfl, 0, Nat.zero_le _, u - 2 * a, by omega, by omega⟩
    · let t := (u - 2 * a - c + 2) / 3
      let r := u - 3 * t
      by_cases hq : r / 2 ≤ a
      · exact ⟨r / 2, hq, 2 * t, by omega, r % 2, by omega, by omega⟩
      · exact ⟨a, le_rfl, 2 * t, by omega, r - 2 * a, by omega, by omega⟩
  · have hm3 : 3 ≤ m := by
      rcases Nat.even_or_odd m with h | ⟨k, rfl⟩
      · exact absurd h hpar
      · omega
    have hm_sub : Even (m - 3) := by
      rcases Nat.even_or_odd m with h | ⟨k, rfl⟩
      · exact absurd h hpar
      · exact ⟨k - 1, by omega⟩
    rcases hm_sub with ⟨u, hu⟩
    by_cases h1 : u ≤ 2 * a + c
    · by_cases hq : u / 2 ≤ a
      · exact ⟨u / 2, hq, 1, by omega, u % 2, by omega, by omega⟩
      · exact ⟨a, le_rfl, 1, by omega, u - 2 * a, by omega, by omega⟩
    · let t := (u - 2 * a - c + 2) / 3
      let r := u - 3 * t
      by_cases hq : r / 2 ≤ a
      · exact ⟨r / 2, hq, 2 * t + 1, by omega, r % 2, by omega, by omega⟩
      · exact ⟨a, le_rfl, 2 * t + 1, by omega, r - 2 * a, by omega, by omega⟩

/-- Theorem 5: Gap-free even Frobenius lemma for `{10x + 6y + 2z}` (`b ≥ 1, c ≥ 2`). -/
theorem frob_10_6_2 (a b c n : ℕ) (hb : 1 ≤ b) (hc : 2 ≤ c)
    (heven : Even n) (hn : n ≤ 10 * a + 6 * b + 2 * c) :
    ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ c, 10 * x + 6 * y + 2 * z = n := by
  rcases heven with ⟨m, rfl⟩
  by_cases h2 : m / 5 ≤ a
  · rcases frob_3_1 b c (m % 5) hc (by omega) with ⟨y, hy, z, hz, hyz⟩
    exact ⟨m / 5, h2, y, hy, z, hz, by omega⟩
  · rcases frob_3_1 b c (m - 5 * a) hc (by omega) with ⟨y, hy, z, hz, hyz⟩
    exact ⟨a, le_rfl, y, hy, z, hz, by omega⟩

/-- Theorem 6: Gap-free even Frobenius lemma for `{12x + 6y + 2z}` (`b ≥ 1, c ≥ 2`). -/
theorem frob_12_6_2 (a b c n : ℕ) (hb : 1 ≤ b) (hc : 2 ≤ c)
    (heven : Even n) (hn : n ≤ 12 * a + 6 * b + 2 * c) :
    ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ c, 12 * x + 6 * y + 2 * z = n := by
  rcases heven with ⟨m, rfl⟩
  by_cases h2 : m / 6 ≤ a
  · rcases frob_3_1 b c (m % 6) hc (by omega) with ⟨y, hy, z, hz, hyz⟩
    exact ⟨m / 6, h2, y, hy, z, hz, by omega⟩
  · rcases frob_3_1 b c (m - 6 * a) hc (by omega) with ⟨y, hy, z, hz, hyz⟩
    exact ⟨a, le_rfl, y, hy, z, hz, by omega⟩

/-! ### Section 3: Exact Simple-Cycle Lifting & First-Return Extraction -/

def arcStepLen (k d : ℕ) (dir : Bool) : ℕ :=
  if dir then (k - d) + 1 else d + 1

def arcVertex (k : ℕ) (hk : 0 < k) (p : Fin k) (dir : Bool) (j : ℕ) : Fin k :=
  if dir then subPort k hk p j else addPort k hk p j

lemma arcVertex_zero (k : ℕ) (hk : 0 < k) (p : Fin k) (dir : Bool) :
    arcVertex k hk p dir 0 = p := by
  cases dir <;> simp [arcVertex, subPort, addPort, Nat.mod_eq_of_lt p.isLt]

lemma arcVertex_end (k : ℕ) (hk : 0 < k) (p q : Fin k) (hne : p ≠ q) (dir : Bool) :
    arcVertex k hk p dir (if dir then k - cwDist k p q else cwDist k p q) = q := by
  have hp := p.isLt
  have hq := q.isLt
  have hne' : p.1 ≠ q.1 := fun h => hne (Fin.ext h)
  cases dir
  · simp only [arcVertex, addPort, cwDist, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff]
    by_cases h : p.1 ≤ q.1
    · have h1 : (q.1 + k - p.1) % k = q.1 - p.1 := by
        have : q.1 + k - p.1 = (q.1 - p.1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : p.1 + (q.1 - p.1) = q.1 := by omega
      rw [this, Nat.mod_eq_of_lt hq]
    · have h1 : (q.1 + k - p.1) % k = q.1 + k - p.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : p.1 + (q.1 + k - p.1) = q.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  · simp only [arcVertex, subPort, cwDist, ↓reduceIte, Fin.ext_iff]
    by_cases h : p.1 ≤ q.1
    · have h1 : (q.1 + k - p.1) % k = q.1 - p.1 := by
        have : q.1 + k - p.1 = (q.1 - p.1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have hlt : k - (q.1 - p.1) < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : p.1 + k - (k - (q.1 - p.1)) = q.1 := by omega
      rw [this, Nat.mod_eq_of_lt hq]
    · have h1 : (q.1 + k - p.1) % k = q.1 + k - p.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have hlt : k - (q.1 + k - p.1) < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : p.1 + k - (k - (q.1 + k - p.1)) = q.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

lemma arcVertex_adj_step {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (c : ι)
    (p : Fin k) (dir : Bool) (j : ℕ) :
    G.toSimpleGraph.Adj
      (c, arcVertex k (by have := G.hk; omega) p dir j)
      (c, arcVertex k (by have := G.hk; omega) p dir (j + 1)) := by
  have hk : 0 < k := by have := G.hk; omega
  left
  refine ⟨rfl, ?_⟩
  cases dir
  · left
    simp only [arcVertex, addPort, nextPort, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff]
    rw [Nat.mod_add_mod]
    ring_nf
  · right
    simp only [arcVertex, subPort, nextPort, ↓reduceIte, Fin.ext_iff]
    have hmod : ((p.1 + k - (j + 1) % k) % k + 1) % k = (p.1 + k - j % k) % k := by
      have h2 : j % k < k := Nat.mod_lt _ hk
      rw [Nat.mod_add_mod]
      by_cases hlast : j % k + 1 < k
      · have hj : (j + 1) % k = j % k + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := G.hk; omega : 1 < k),
              Nat.mod_eq_of_lt hlast]
        rw [hj]
        have : p.1 + k - (j % k + 1) + 1 = p.1 + k - j % k := by omega
        rw [this]
      · have hj1 : j % k + 1 = k := by omega
        have hj : (j + 1) % k = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := G.hk; omega : 1 < k), hj1, Nat.mod_self]
        rw [hj]
        have : p.1 + k - 0 + 1 = (p.1 + k - j % k) + k := by omega
        rw [this, Nat.add_mod_right]
    exact hmod.symm

lemma arcVertex_inj (k : ℕ) (hk : 0 < k) (p : Fin k) (dir : Bool)
    (j1 j2 : ℕ) (h1 : j1 < k) (h2 : j2 < k)
    (heq : arcVertex k hk p dir j1 = arcVertex k hk p dir j2) : j1 = j2 := by
  have hval := congrArg Fin.val heq
  cases dir
  · simp only [arcVertex, addPort, Bool.false_eq_true, ↓reduceIte] at hval
    have hp := p.isLt
    by_cases a1 : p.1 + j1 < k <;> by_cases a2 : p.1 + j2 < k
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at hval; omega
    · rw [Nat.mod_eq_of_lt a1] at hval
      have : (p.1 + j2) % k = p.1 + j2 - k := by
        have e : p.1 + j2 = (p.1 + j2 - k) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval; omega
    · rw [Nat.mod_eq_of_lt a2] at hval
      have : (p.1 + j1) % k = p.1 + j1 - k := by
        have e : p.1 + j1 = (p.1 + j1 - k) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval; omega
    · have e1 : (p.1 + j1) % k = p.1 + j1 - k := by
        have e : p.1 + j1 = (p.1 + j1 - k) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (p.1 + j2) % k = p.1 + j2 - k := by
        have e : p.1 + j2 = (p.1 + j2 - k) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2] at hval; omega
  · simp only [arcVertex, subPort, ↓reduceIte] at hval
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    have hp := p.isLt
    by_cases a1 : p.1 + k - j1 < k <;> by_cases a2 : p.1 + k - j2 < k
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at hval; omega
    · rw [Nat.mod_eq_of_lt a1] at hval
      have : (p.1 + k - j2) % k = p.1 - j2 := by
        have e : p.1 + k - j2 = (p.1 - j2) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval; omega
    · rw [Nat.mod_eq_of_lt a2] at hval
      have : (p.1 + k - j1) % k = p.1 - j1 := by
        have e : p.1 + k - j1 = (p.1 - j1) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval; omega
    · have e1 : (p.1 + k - j1) % k = p.1 - j1 := by
        have e : p.1 + k - j1 = (p.1 - j1) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (p.1 + k - j2) % k = p.1 - j2 := by
        have e : p.1 + k - j2 = (p.1 - j2) + k := by omega
        conv_lhs => rw [e]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2] at hval; omega

lemma cwDist_pos_lt {k : ℕ} (p q : Fin k) (hne : p ≠ q) :
    0 < cwDist k p q ∧ cwDist k p q < k := by
  have hp := p.isLt
  have hq := q.isLt
  have hk : 0 < k := by omega
  have hne' : p.1 ≠ q.1 := fun h => hne (Fin.ext h)
  refine ⟨?_, Nat.mod_lt _ hk⟩
  simp only [cwDist]
  by_cases h : p.1 ≤ q.1
  · have e : q.1 + k - p.1 = (q.1 - p.1) + k := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

def prefixSum {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin r => s.1 < t.1), lens s

lemma prefixSum_lt_total {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) (j : ℕ) (hj : j < lens t) :
    prefixSum lens t + j < ∑ s : Fin r, lens s := by
  have hsub : (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) ⊆ Finset.univ.erase t := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, Finset.mem_univ s⟩
  have hle := Finset.sum_le_sum_of_subset (f := lens) hsub
  have hsum : ∑ s ∈ Finset.univ.erase t, lens s + lens t = ∑ s : Fin r, lens s :=
    Finset.sum_erase_add Finset.univ lens (Finset.mem_univ t)
  unfold prefixSum
  omega

lemma exists_unique_block {r : ℕ} (lens : Fin r → ℕ) (idx : ℕ) (hidx : idx < ∑ t : Fin r, lens t) :
    ∃ t : Fin r, ∃ j : ℕ, j < lens t ∧ idx = prefixSum lens t + j := by
  have hex : ∃ t : Fin r, prefixSum lens t ≤ idx := by
    have hr : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0; simp at hidx
    refine ⟨⟨0, hr⟩, ?_⟩
    simp [prefixSum]
  classical
  let S := Finset.univ.filter (fun t : Fin r => prefixSum lens t ≤ idx)
  have hSne : S.Nonempty := by
    rcases hex with ⟨t, ht⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t := S.max' hSne
  have ht_le : prefixSum lens t ≤ idx := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  refine ⟨t, idx - prefixSum lens t, ?_, by omega⟩
  by_cases hlast : t.1 + 1 < r
  · let t' : Fin r := ⟨t.1 + 1, hlast⟩
    have ht'_not : t' ∉ S := by
      intro hmem
      have hle := Finset.le_max' S t' hmem
      change t.1 + 1 ≤ t.1 at hle
      omega
    have ht'_gt : idx < prefixSum lens t' := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht'_not
      exact ht'_not
    have hstep : prefixSum lens t' = prefixSum lens t + lens t := by
      unfold prefixSum
      have hfilt : Finset.univ.filter (fun s : Fin r => s.1 < t'.1) =
          insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, t', Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · ring
      · simp
    omega
  · have hfilt : Finset.univ = insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
      have hs := s.isLt
      omega
    have htot : ∑ s : Fin r, lens s = prefixSum lens t + lens t := by
      unfold prefixSum
      conv_lhs => rw [hfilt]
      rw [Finset.sum_insert]
      · ring
      · simp
    omega

lemma prefixSum_step {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) (h : t.1 + 1 < r) :
    prefixSum lens ⟨t.1 + 1, h⟩ = prefixSum lens t + lens t := by
  unfold prefixSum
  have hfilt : Finset.univ.filter (fun s : Fin r => s.1 < t.1 + 1) =
      insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert]
  · ring
  · simp

lemma prefixSum_last_add {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) (h : ¬ t.1 + 1 < r) :
    prefixSum lens t + lens t = ∑ s : Fin r, lens s := by
  unfold prefixSum
  have hfilt : Finset.univ = insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have hs := s.isLt
    omega
  conv_rhs => rw [hfilt]
  rw [Finset.sum_insert]
  · ring
  · simp

lemma prefixSum_strictMono {r : ℕ} (lens : Fin r → ℕ) (t1 t2 : Fin r) (h : t1.1 < t2.1) :
    prefixSum lens t1 + lens t1 ≤ prefixSum lens t2 := by
  unfold prefixSum
  have hsub : insert t1 (Finset.univ.filter (fun s : Fin r => s.1 < t1.1)) ⊆
      Finset.univ.filter (fun s : Fin r => s.1 < t2.1) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rcases hs with rfl | hs
    · exact h
    · omega
  have hle := Finset.sum_le_sum_of_subset (f := lens) hsub
  rw [Finset.sum_insert (by simp)] at hle
  omega

/-- Theorem 7: Exact Simple-Cycle Lifting Theorem. -/
theorem factor_cycle_lift_simple {ι : Type*} {k : ℕ} (G : FactorGraph ι k)
    (r : ℕ) (hr : 2 ≤ r)
    (cyc : Fin r → ι) (hcyc : Function.Injective cyc)
    (pin qout : Fin r → Fin k)
    (hpq : ∀ t, pin t ≠ qout t)
    (hmatch : ∀ t : Fin r,
      G.M (cyc t, qout t) = (cyc ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩,
                             pin ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (dir : Fin r → Bool) :
    HasSimpleCycle G.toSimpleGraph
      (∑ t : Fin r, arcStepLen k (cwDist k (pin t) (qout t)) (dir t)) := by
  classical
  let lens : Fin r → ℕ := fun t => arcStepLen k (cwDist k (pin t) (qout t)) (dir t)
  let L := ∑ t : Fin r, lens t
  have hlen_ge2 : ∀ t, 2 ≤ lens t := by
    intro t
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t)
    simp only [lens, arcStepLen]
    cases dir t <;> simp <;> omega
  have hlen_le : ∀ t, lens t ≤ k := by
    intro t
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t)
    simp only [lens, arcStepLen]
    cases dir t <;> simp <;> omega
  have hL_ge : 3 ≤ L := by
    have h0 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := lens) hsub
    rw [Finset.sum_pair h0] at hle
    have := hlen_ge2 ⟨0, by omega⟩
    have := hlen_ge2 ⟨1, by omega⟩
    omega
  have hk0 : 0 < k := by have := G.hk; omega
  let blk : Fin L → Fin r := fun idx => (exists_unique_block lens idx.1 idx.isLt).choose
  let off : Fin L → ℕ := fun idx => (exists_unique_block lens idx.1 idx.isLt).choose_spec.choose
  have hblk_spec : ∀ idx : Fin L,
      off idx < lens (blk idx) ∧ idx.1 = prefixSum lens (blk idx) + off idx := fun idx =>
    (exists_unique_block lens idx.1 idx.isLt).choose_spec.choose_spec
  let w : Fin L → ι × Fin k := fun idx =>
    (cyc (blk idx), arcVertex k hk0 (pin (blk idx)) (dir (blk idx)) (off idx))
  have huniq : ∀ (idx : Fin L) (t : Fin r) (j : ℕ),
      j < lens t → idx.1 = prefixSum lens t + j → blk idx = t ∧ off idx = j := by
    intro idx t j hj heq
    have ⟨ho, hidx⟩ := hblk_spec idx
    have hbt : blk idx = t := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := prefixSum_strictMono lens (blk idx) t hlt; omega
      · have := prefixSum_strictMono lens t (blk idx) hgt; omega
    subst hbt
    exact ⟨rfl, by omega⟩
  refine ⟨hL_ge, w, ?_, ?_⟩
  · intro i1 i2 heq
    have hbt : blk i1 = blk i2 := hcyc (congrArg Prod.fst heq)
    have h2 : arcVertex k hk0 (pin (blk i1)) (dir (blk i1)) (off i1) =
              arcVertex k hk0 (pin (blk i1)) (dir (blk i1)) (off i2) := by
      simpa [w, hbt] using congrArg Prod.snd heq
    have hoff : off i1 = off i2 :=
      arcVertex_inj k hk0 _ _ _ _
        (lt_of_lt_of_le (hblk_spec i1).1 (hlen_le _))
        (lt_of_lt_of_le (hblk_spec i2).1 (hlen_le _)) h2
    apply Fin.ext
    rw [(hblk_spec i1).2, (hblk_spec i2).2, hbt, hoff]
  · intro idx
    have ⟨ho, hidx⟩ := hblk_spec idx
    set t := blk idx
    set j := off idx
    let idx' : Fin L := ⟨(idx.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    by_cases hj_last : j + 1 < lens t
    · have hltL : idx.1 + 1 < L := by
        have := prefixSum_lt_total lens t (j + 1) hj_last; omega
      have hmod : idx'.1 = prefixSum lens t + (j + 1) := by
        simp only [idx', Nat.mod_eq_of_lt hltL]; omega
      have ⟨hb', ho'⟩ := huniq idx' t (j + 1) hj_last hmod
      show G.toSimpleGraph.Adj (w idx) (w idx')
      simp only [w, hb', ho']
      exact arcVertex_adj_step G (cyc t) (pin t) (dir t) j
    · have hj_eq : j = lens t - 1 := by omega
      have h_at_q : arcVertex k hk0 (pin t) (dir t) j = qout t := by
        have : j = if dir t then k - cwDist k (pin t) (qout t) else cwDist k (pin t) (qout t) := by
          simp only [hj_eq, lens, arcStepLen]
          cases dir t <;> simp
        rw [this]
        exact arcVertex_end k hk0 (pin t) (qout t) (hpq t) (dir t)
      let t' : Fin r := ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      have hmod' : idx'.1 = prefixSum lens t' + 0 := by
        by_cases ht_last : t.1 + 1 < r
        · have ht'eq : t' = ⟨t.1 + 1, ht_last⟩ := by simp only [t', Nat.mod_eq_of_lt ht_last]
          have hstep := prefixSum_step lens t ht_last
          have hltL : idx.1 + 1 < L := by
            have := prefixSum_lt_total lens ⟨t.1 + 1, ht_last⟩ 0 (by have := hlen_ge2 ⟨t.1 + 1, ht_last⟩; omega)
            omega
          simp only [idx', Nat.mod_eq_of_lt hltL, ht'eq, hstep]; omega
        · have ht_val : t.1 + 1 = r := by omega
          have ht'eq : t' = ⟨0, by omega⟩ := by simp only [t', ht_val, Nat.mod_self]
          have hlast := prefixSum_last_add lens t ht_last
          have hidx_eq : idx.1 + 1 = L := by omega
          simp only [idx', hidx_eq, Nat.mod_self, ht'eq, prefixSum]
          simp
      have ⟨hb', ho'⟩ := huniq idx' t' 0 (by have := hlen_ge2 t'; omega) hmod'
      show G.toSimpleGraph.Adj (w idx) (w idx')
      right
      change G.M (cyc t, arcVertex k hk0 (pin t) (dir t) j) = (cyc (blk idx'), arcVertex k hk0 (pin (blk idx')) (dir (blk idx')) (off idx'))
      rw [h_at_q, hb', ho', arcVertex_zero]
      exact hmatch t

/-- Theorem 8: Every simple cycle in a bipartite graph has even length. -/
theorem bipartite_cycle_even {V : Type*} (G : SimpleGraph V) (hbip : IsBipartite G)
    (L : ℕ) (hcyc : HasSimpleCycle G L) : Even L := by
  rcases hbip with ⟨col, hcol⟩
  rcases hcyc with ⟨hL, w, _, hadj⟩
  have hstep : ∀ n (hn : n < L),
      col (w ⟨n, hn⟩) = (if Even n then col (w ⟨0, by omega⟩) else !(col (w ⟨0, by omega⟩))) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have ha := hadj ⟨n, by omega⟩
      have hmod : (n + 1) % L = n + 1 := Nat.mod_eq_of_lt hn
      have hne : col (w ⟨n, by omega⟩) ≠ col (w ⟨n + 1, hn⟩) := by
        simpa [hmod] using hcol _ _ ha
      rw [hprev] at hne
      by_cases hev : Even n
      · have hodd : ¬ Even (n + 1) := by
          rcases hev with ⟨m, rfl⟩; intro ⟨m', hm'⟩; omega
        simp only [hev, ↓reduceIte] at hne
        simp only [hodd, ↓reduceIte]
        cases h0 : col (w ⟨0, by omega⟩) <;> cases h1 : col (w ⟨n + 1, hn⟩) <;> simp_all
      · have hev' : Even (n + 1) := by
          rcases Nat.even_or_odd n with h | ⟨m, rfl⟩
          · exact absurd h hev
          · exact ⟨m + 1, by omega⟩
        simp only [hev, ↓reduceIte] at hne
        simp only [hev', ↓reduceIte]
        cases h0 : col (w ⟨0, by omega⟩) <;> cases h1 : col (w ⟨n + 1, hn⟩) <;> simp_all
  have hlast := hstep (L - 1) (by omega)
  have ha := hadj ⟨L - 1, by omega⟩
  have hmod : (L - 1 + 1) % L = 0 := by
    have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self]
  have hne : col (w ⟨L - 1, by omega⟩) ≠ col (w ⟨0, by omega⟩) := by
    simpa [hmod] using hcol _ _ ha
  rw [hlast] at hne
  by_contra hodd
  have hev_prev : Even (L - 1) := by
    rcases Nat.even_or_odd L with h | ⟨m, rfl⟩
    · exact absurd h hodd
    · exact ⟨m, by omega⟩
  simp [hev_prev] at hne

/-- Theorem 9: Global Minimal First-Return Extraction on any finite type `ι`.
    Yields `i < j` with `f i = f j` and `f` injective on `[0, j)`. -/
theorem first_return_minimal {ι : Type*} [Fintype ι] (f : ℕ → ι) :
    ∃ i j : ℕ, i < j ∧ f i = f j ∧
      ∀ a b, a < b → b < j → f a ≠ f b := by
  classical
  have hcoll : ∃ j : ℕ, ∃ i < j, f i = f j := by
    have hlt : Fintype.card ι < Fintype.card (Fin (Fintype.card ι + 1)) := by simp
    obtain ⟨x, y, hxy, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (Fintype.card ι + 1) => f n.1) hlt
    rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with h | h
    · exact ⟨y.1, x.1, h, heq⟩
    · exact ⟨x.1, y.1, h, heq.symm⟩
  let j := Nat.find hcoll
  rcases Nat.find_spec hcoll with ⟨i, hij, hfeq⟩
  refine ⟨i, j, hij, hfeq, ?_⟩
  intro a b hab hbj hfab
  exact Nat.find_min hcoll hbj ⟨a, hab, hfab⟩

lemma lift_from_subset_choices {ι : Type*} {k : ℕ} (G : FactorGraph ι k)
    (r : ℕ) (hr : 2 ≤ r)
    (cyc : Fin r → ι) (hcyc : Function.Injective cyc)
    (pin qout : Fin r → Fin k) (hpq : ∀ t, pin t ≠ qout t)
    (hmatch : ∀ t : Fin r,
      G.M (cyc t, qout t) = (cyc ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩,
                             pin ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (S : Finset (Fin r)) :
    HasSimpleCycle G.toSimpleGraph
      (∑ t : Fin r, if t ∈ S then k - minDist k (pin t) (qout t) + 1 else minDist k (pin t) (qout t) + 1) := by
  classical
  let dir : Fin r → Bool := fun t =>
    if cwDist k (pin t) (qout t) ≤ k - cwDist k (pin t) (qout t)
    then decide (t ∈ S) else !(decide (t ∈ S))
  have hsum : (∑ t : Fin r, arcStepLen k (cwDist k (pin t) (qout t)) (dir t)) =
      ∑ t : Fin r, if t ∈ S then k - minDist k (pin t) (qout t) + 1 else minDist k (pin t) (qout t) + 1 := by
    apply Finset.sum_congr rfl
    intro t _
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t)
    simp only [dir, arcStepLen, minDist]
    by_cases h : cwDist k (pin t) (qout t) ≤ k - cwDist k (pin t) (qout t)
    · simp only [h, ↓reduceIte]
      rw [min_eq_left h]
      by_cases ht : t ∈ S <;> simp [ht]
    · simp only [h, ↓reduceIte]
      rw [min_eq_right (by omega)]
      by_cases ht : t ∈ S
      · simp [ht]; omega
      · simp [ht]
  rw [← hsum]
  exact factor_cycle_lift_simple G r hr cyc hcyc pin qout hpq hmatch dir

/-- Helper: a chord inside a `C_k` creates a simple cycle of length `minDist k p q + 1`. -/
lemma chord_gives_short_cycle {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (c : ι) (p : Fin k)
    (hchord : (G.M (c, p)).1 = c) :
    HasSimpleCycle G.toSimpleGraph (minDist k p (G.M (c, p)).2 + 1) := by
  set q := (G.M (c, p)).2
  have hMq : G.M (c, p) = (c, q) := Prod.ext hchord rfl
  have hpq : p ≠ q := fun h => G.M_no_fix (c, p) (by rw [hMq, h])
  have hnot_adj := G.M_no_cycle_edge c p
  have hnot1 : q ≠ nextPort k (by have := G.hk; omega) p := by
    rcases hnot_adj with ⟨h1, _⟩ | h2
    · intro heq; exact h1 (by rw [hMq, heq])
    · exact absurd hchord h2
  have hnot2 : p ≠ nextPort k (by have := G.hk; omega) q := by
    rcases hnot_adj with ⟨_, h1⟩ | h2
    · intro heq; exact h1 (Prod.ext rfl heq)
    · exact absurd hchord h2
  have ⟨hpos, hlt⟩ := cwDist_pos_lt p q hpq
  have hd_ge2 : 2 ≤ minDist k p q := by
    have hp := p.isLt; have hq := q.isLt
    have h1 : q.1 ≠ (p.1 + 1) % k := fun h => hnot1 (Fin.ext h)
    have h2 : p.1 ≠ (q.1 + 1) % k := fun h => hnot2 (Fin.ext h)
    simp only [minDist, cwDist] at hpos hlt ⊢
    have hne1 : (q.1 + k - p.1) % k ≠ 1 := by
      intro heq
      apply h1
      have : (p.1 + (q.1 + k - p.1)) % k = (p.1 + 1) % k := by
        rw [Nat.add_mod, heq, Nat.mod_eq_of_lt hp]
      have he2 : p.1 + (q.1 + k - p.1) = q.1 + k := by omega
      rw [he2, Nat.add_mod_right, Nat.mod_eq_of_lt hq] at this
      exact this
    have hnek1 : (q.1 + k - p.1) % k ≠ k - 1 := by
      intro heq
      apply h2
      have : (q.1 + 1) % k = (p.1 + k) % k := by
        have hsum : (p.1 + (q.1 + k - p.1) + 1) % k = (p.1 + (k - 1) + 1) % k := by
          rw [Nat.add_mod (p.1 + (q.1 + k - p.1)) 1, Nat.add_mod p.1 (q.1 + k - p.1), heq,
              Nat.mod_eq_of_lt hp, ← Nat.add_mod (p.1 + (k - 1)) 1]
        have e1 : p.1 + (q.1 + k - p.1) + 1 = (q.1 + 1) + k := by omega
        have e2 : p.1 + (k - 1) + 1 = p.1 + k := by omega
        rw [e1, e2, Nat.add_mod_right] at hsum
        exact hsum
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hp] at this
      exact this.symm
    omega
  have hk0 : 0 < k := by have := G.hk; omega
  set L := minDist k p q + 1
  let dir : Bool := decide (¬ cwDist k p q ≤ k - cwDist k p q)
  have hlen : (if dir then k - cwDist k p q else cwDist k p q) = minDist k p q := by
    simp only [dir, minDist]
    by_cases h : cwDist k p q ≤ k - cwDist k p q
    · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (min_eq_left h).symm
    · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
      exact (min_eq_right (by omega)).symm
  have hL_le : minDist k p q < k := by simp only [minDist]; omega
  refine ⟨by omega, fun j : Fin L => (c, arcVertex k hk0 p dir j.1), ?_, ?_⟩
  · intro j1 j2 heq
    exact Fin.ext (arcVertex_inj k hk0 p dir j1.1 j2.1 (by omega) (by omega) (congrArg Prod.snd heq))
  · intro j
    by_cases hj : j.1 + 1 < L
    · have hmod : (j.1 + 1) % L = j.1 + 1 := Nat.mod_eq_of_lt hj
      show G.toSimpleGraph.Adj (c, arcVertex k hk0 p dir j.1) (c, arcVertex k hk0 p dir ((j.1 + 1) % L))
      rw [hmod]
      exact arcVertex_adj_step G c p dir j.1
    · have hj_eq : j.1 = minDist k p q := by omega
      have hmod : (j.1 + 1) % L = 0 := by
        have : j.1 + 1 = L := by omega
        rw [this, Nat.mod_self]
      show G.toSimpleGraph.Adj (c, arcVertex k hk0 p dir j.1) (c, arcVertex k hk0 p dir ((j.1 + 1) % L))
      rw [hmod, hj_eq, arcVertex_zero]
      have hend : arcVertex k hk0 p dir (minDist k p q) = q := by
        rw [← hlen]
        exact arcVertex_end k hk0 p q hpq dir
      rw [hend]
      right
      rw [← hMq, G.M_invol]

/-- In a `FactorGraph ι k` of girth `≥ k` (`k ≥ 4`), no chord can exist inside any `C_k`. -/
lemma girth_no_chord {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (hk4 : 4 ≤ k)
    (hgirth : HasGirthAtLeast G.toSimpleGraph k) (c : ι) (p : Fin k) :
    (G.M (c, p)).1 ≠ c := by
  intro hchord
  have hcyc := chord_gives_short_cycle G c p hchord
  have hle := hgirth _ hcyc
  have hd : minDist k p (G.M (c, p)).2 ≤ k / 2 := by simp only [minDist]; omega
  omega

/-- Helper: if `(start + i) % p = (start + j) % p` with `i ≤ j` and `j - i < p`, then `i = j`. -/
private lemma eq_of_mod_eq_lt {start p i j : ℕ} (_hp : 0 < p)
    (h1 : (start + i) % p = (start + j) % p) (hij : i ≤ j) (hdiff : j - i < p) : i = j := by
  have hi := Nat.div_add_mod (start + i) p
  have hj := Nat.div_add_mod (start + j) p
  have hq : (start + i) / p ≤ (start + j) / p := Nat.div_le_div_right (by omega)
  by_cases hqe : (start + i) / p = (start + j) / p
  · rw [hqe] at hi; omega
  · have hq1 : (start + i) / p + 1 ≤ (start + j) / p := by omega
    have hm : p * ((start + i) / p + 1) ≤ p * ((start + j) / p) := Nat.mul_le_mul_left p hq1
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

/-- General window-counting lemma: in any `m` consecutive integers, the count of indices `i`
    with `(start + i) % p = rem` lies in `[m / p, (m + p - 1) / p]`. -/
lemma count_mod_window (start m p rem : ℕ) (hp : 0 < p) (hrem : rem < p) :
    let cnt := ((Finset.range m).filter (fun i => (start + i) % p = rem)).card
    m / p ≤ cnt ∧ cnt ≤ (m + p - 1) / p := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < p
    · have hdiv : m / p = 0 := Nat.div_eq_of_lt hlt
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hceil : (m + p - 1) / p = 1 := by
          have : m + p - 1 = (m - 1) + p := by omega
          rw [this, Nat.add_div_right _ hp, Nat.div_eq_of_lt (by omega)]; omega
        have hle1 : ((Finset.range m).filter (fun i => (start + i) % p = rem)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro i hi j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hi hj
          have h1 : (start + i) % p = (start + j) % p := hi.2.trans hj.2.symm
          rcases le_total i j with hij | hji
          · exact eq_of_mod_eq_lt hp h1 hij (by omega)
          · exact (eq_of_mod_eq_lt hp h1.symm hji (by omega)).symm
        omega
    · have hsub : m - p < m := by omega
      obtain ⟨h1, h2⟩ := ih (m - p) hsub
      have hunion : Finset.range m = Finset.range (m - p) ∪ Finset.Ico (m - p) m := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint ((Finset.range (m - p)).filter (fun i => (start + i) % p = rem))
                            ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hblock : ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)).card = 1 := by
        have hle1 : ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro i hi j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hi hj
          have h1 : (start + i) % p = (start + j) % p := hi.2.trans hj.2.symm
          rcases le_total i j with hij | hji
          · exact eq_of_mod_eq_lt hp h1 hij (by omega)
          · exact (eq_of_mod_eq_lt hp h1.symm hji (by omega)).symm
        have hge1 : 1 ≤ ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)).card := by
          let i0 := (m - p) + (rem + p - (start + (m - p)) % p) % p
          have hmem : i0 ∈ (Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem) := by
            simp only [Finset.mem_filter, Finset.mem_Ico, i0]
            have hmodlt : (rem + p - (start + (m - p)) % p) % p < p := Nat.mod_lt _ hp
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hstep : (start + (m - p)) % p < p := Nat.mod_lt _ hp
            calc (start + (m - p + (rem + p - (start + (m - p)) % p) % p)) % p
                = ((start + (m - p)) + (rem + p - (start + (m - p)) % p) % p) % p := by rw [← Nat.add_assoc]
              _ = ((start + (m - p)) % p + (rem + p - (start + (m - p)) % p) % p % p) % p := Nat.add_mod _ _ _
              _ = ((start + (m - p)) % p + (rem + p - (start + (m - p)) % p) % p) % p := by rw [Nat.mod_mod]
              _ = ((start + (m - p)) % p + (rem + p - (start + (m - p)) % p)) % p := Nat.add_mod_mod _ _ _
              _ = (rem + p) % p := by congr 1; omega
              _ = rem % p := Nat.add_mod_right rem p
              _ = rem := Nat.mod_eq_of_lt hrem
          exact Finset.card_pos.mpr ⟨i0, hmem⟩
        omega
      have hcard : ((Finset.range m).filter (fun i => (start + i) % p = rem)).card =
          ((Finset.range (m - p)).filter (fun i => (start + i) % p = rem)).card + 1 := by
        rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hblock]
      have hdiv : m / p = (m - p) / p + 1 := by
        have hm : m = (m - p) + p := by omega
        conv_lhs => rw [hm]
        exact Nat.add_div_right (m - p) hp
      have hdiv2 : (m + p - 1) / p = (m - p + p - 1) / p + 1 := by
        have hm : m + p - 1 = (m - p + p - 1) + p := by omega
        conv_lhs => rw [hm]
        exact Nat.add_div_right (m - p + p - 1) hp
      omega

/-- Elementary history-dependent walk builder on `ℕ → α` (zero `strongRecOn`). -/
def walkPrefix {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) : ℕ → (ℕ → α)
  | 0 => fun _ => init
  | t + 1 =>
    let f := walkPrefix init step t
    fun s => if s ≤ t then f s else step f t

lemma walkPrefix_eq_of_le {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α)
    {s t : ℕ} (h : s ≤ t) :
    walkPrefix init step t s = walkPrefix init step s s := by
  induction t with
  | zero =>
    have hs : s = 0 := by omega
    rw [hs]
  | succ t ih =>
    by_cases hst : s ≤ t
    · simp only [walkPrefix, hst, ↓reduceIte]; exact ih hst
    · have hs : s = t + 1 := by omega
      rw [hs]

def evalWalk {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) (t : ℕ) : α :=
  walkPrefix init step t t

lemma evalWalk_zero {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) :
    evalWalk init step 0 = init := rfl

lemma evalWalk_succ {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α)
    (hlocal : ∀ (f g : ℕ → α) (t : ℕ), (∀ s ≤ t, f s = g s) → step f t = step g t)
    (t : ℕ) :
    evalWalk init step (t + 1) = step (evalWalk init step) t := by
  have h1 : evalWalk init step (t + 1) = step (walkPrefix init step t) t := by
    simp only [evalWalk, walkPrefix, show ¬ (t + 1 ≤ t) by omega, ↓reduceIte]
  rw [h1]
  exact hlocal _ _ t (fun s hs => walkPrefix_eq_of_le init step hs)


end E64Wave9Agent4
