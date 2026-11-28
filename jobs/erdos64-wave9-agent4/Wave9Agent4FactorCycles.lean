import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 9 Free Agent #4
## Unconditional Unbounded-n Closure of Cubic C_k-Factor Families via
## Scheduled-Turn First-Return Walks & Sign-Choice Conflict Avoidance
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

def cwDist (k : ℕ) (p q : Fin k) : ℕ :=
  (q.1 + k - p.1) % k

def minDist (k : ℕ) (p q : Fin k) : ℕ :=
  min (cwDist k p q) (k - cwDist k p q)

structure FactorGraph (ι : Type*) (k : ℕ) where
  hk : 3 ≤ k
  M : ι × Fin k → ι × Fin k
  M_invol : ∀ x, M (M x) = x
  M_no_fix : ∀ x, M x ≠ x
  M_no_cycle_edge : ∀ i (p : Fin k),
    (M (i, p) ≠ (i, nextPort k (by omega) p) ∧
     (i, p) ≠ (i, nextPort k (by omega) (M (i, p)).2)) ∨ (M (i, p)).1 ≠ i

def FactorGraph.toSimpleGraph {ι : Type*} {k : ℕ} (G : FactorGraph ι k) :
    SimpleGraph (ι × Fin k) where
  Adj u v :=
    (u.1 = v.1 ∧ (v.2 = nextPort k (by have := G.hk; omega) u.2 ∨
                  u.2 = nextPort k (by have := G.hk; omega) v.2)) ∨
    G.M u = v
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2 | h2⟩ | hM
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr (by rw [← hM, G.M_invol])⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, h2 | h2⟩ | hM
    · have hk := G.hk; have : u.2.1 = (u.2.1 + 1) % k := congrArg Fin.val h2
      have hlt := u.2.isLt
      by_cases hlast : u.2.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlast] at this; omega
      · have heq : u.2.1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at this; omega
    · have hk := G.hk; have : u.2.1 = (u.2.1 + 1) % k := congrArg Fin.val h2
      have hlt := u.2.isLt
      by_cases hlast : u.2.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlast] at this; omega
      · have heq : u.2.1 + 1 = k := by omega
        rw [heq, Nat.mod_self] at this; omega
    · exact G.M_no_fix u hM⟩

def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ hL : 3 ≤ L, ∃ w : Fin L → V,
    Function.Injective w ∧
    ∀ j : Fin L, G.Adj (w j) (w ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)

def HasDyadicCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e : ℕ, 2 ≤ e ∧ HasSimpleCycle G (2 ^ e)

def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v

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
      · rcases ih (m / 2) (Nat.div_lt_self (by omega) (by omega)) (by omega) with ⟨e, he, h1, h2⟩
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
      rcases Nat.even_or_odd m with h | ⟨k, rfl⟩; exact absurd h hpar; omega
    have hm_sub : Even (m - 3) := by
      rcases Nat.even_or_odd m with h | ⟨k, rfl⟩; exact absurd h hpar; exact ⟨k - 1, by omega⟩
    rcases hm_sub with ⟨u, hu⟩
    have hu_hi : 2 * u + 5 ≤ 4 * a + 3 * b + 2 * c := by omega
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
  have hp := p.isLt; have hq := q.isLt
  have hne' : p.1 ≠ q.1 := fun h => hne (Fin.ext h)
  cases dir
  · simp only [arcVertex, addPort, cwDist, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff]
    by_cases h : p.1 ≤ q.1
    · have h1 : (q.1 + k - p.1) % k = q.1 - p.1 := by
        rw [show q.1 + k - p.1 = (q.1 - p.1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show p.1 + (q.1 - p.1) = q.1 by omega, Nat.mod_eq_of_lt hq]
    · have h1 : (q.1 + k - p.1) % k = q.1 + k - p.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show p.1 + (q.1 + k - p.1) = q.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  · simp only [arcVertex, subPort, cwDist, ↓reduceIte, Fin.ext_iff]
    by_cases h : p.1 ≤ q.1
    · have h1 : (q.1 + k - p.1) % k = q.1 - p.1 := by
        rw [show q.1 + k - p.1 = (q.1 - p.1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hlt : k - (q.1 - p.1) < k := by omega
      rw [h1, Nat.mod_eq_of_lt hlt, show p.1 + k - (k - (q.1 - p.1)) = q.1 by omega, Nat.mod_eq_of_lt hq]
    · have h1 : (q.1 + k - p.1) % k = q.1 + k - p.1 := Nat.mod_eq_of_lt (by omega)
      have hlt : k - (q.1 + k - p.1) < k := by omega
      rw [h1, Nat.mod_eq_of_lt hlt, show p.1 + k - (k - (q.1 + k - p.1)) = q.1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq]

lemma arcVertex_adj_step {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (c : ι)
    (p : Fin k) (dir : Bool) (j : ℕ) :
    G.toSimpleGraph.Adj
      (c, arcVertex k (by have := G.hk; omega) p dir j)
      (c, arcVertex k (by have := G.hk; omega) p dir (j + 1)) := by
  have hk : 0 < k := by have := G.hk; omega
  left; refine ⟨rfl, ?_⟩
  cases dir
  · left; simp only [arcVertex, addPort, nextPort, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff]
    rw [Nat.mod_add_mod]; ring_nf
  · right; simp only [arcVertex, subPort, nextPort, ↓reduceIte, Fin.ext_iff]
    have h2 : j % k < k := Nat.mod_lt _ hk
    rw [Nat.mod_add_mod]
    by_cases hlast : j % k + 1 < k
    · have hj : (j + 1) % k = j % k + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := G.hk; omega : 1 < k), Nat.mod_eq_of_lt hlast]
      rw [hj, show p.1 + k - (j % k + 1) + 1 = p.1 + k - j % k by omega]
    · have hj1 : j % k + 1 = k := by omega
      have hj : (j + 1) % k = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := G.hk; omega : 1 < k), hj1, Nat.mod_self]
      rw [hj, show p.1 + k - 0 + 1 = (p.1 + k - j % k) + k by omega, Nat.add_mod_right]

lemma mod_sub_of_ge {a k : ℕ} (h1 : k ≤ a) (h2 : a < 2 * k) : a % k = a - k := by
  conv_lhs => rw [show a = (a - k) + k by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma arcVertex_inj (k : ℕ) (hk : 0 < k) (p : Fin k) (dir : Bool)
    (j1 j2 : ℕ) (h1 : j1 < k) (h2 : j2 < k)
    (heq : arcVertex k hk p dir j1 = arcVertex k hk p dir j2) : j1 = j2 := by
  have hval := congrArg Fin.val heq; have hp := p.isLt
  cases dir
  · simp only [arcVertex, addPort, Bool.false_eq_true, ↓reduceIte] at hval
    by_cases a1 : p.1 + j1 < k <;> by_cases a2 : p.1 + j2 < k
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at hval; omega
    · rw [Nat.mod_eq_of_lt a1, mod_sub_of_ge (by omega) (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt a2, mod_sub_of_ge (by omega) (by omega)] at hval; omega
    · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at hval; omega
  · simp only [arcVertex, subPort, ↓reduceIte] at hval
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    by_cases a1 : p.1 + k - j1 < k <;> by_cases a2 : p.1 + k - j2 < k
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at hval; omega
    · rw [Nat.mod_eq_of_lt a1, mod_sub_of_ge (by omega) (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt a2, mod_sub_of_ge (by omega) (by omega)] at hval; omega
    · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at hval; omega

lemma cwDist_pos_lt {k : ℕ} (p q : Fin k) (hne : p ≠ q) :
    0 < cwDist k p q ∧ cwDist k p q < k := by
  have hp := p.isLt; have hq := q.isLt
  have hk : 0 < k := by omega
  have hne' : p.1 ≠ q.1 := fun h => hne (Fin.ext h)
  refine ⟨?_, Nat.mod_lt _ hk⟩
  simp only [cwDist]
  by_cases h : p.1 ≤ q.1
  · rw [mod_sub_of_ge (by omega) (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

def prefixSum {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin r => s.1 < t.1), lens s

lemma prefixSum_lt_total {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) (j : ℕ) (hj : j < lens t) :
    prefixSum lens t + j < ∑ s : Fin r, lens s := by
  have hsub : (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) ⊆ Finset.univ.erase t := by
    intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, Finset.mem_univ s⟩
  have hle := Finset.sum_le_sum_of_subset (f := lens) hsub
  have hsum : ∑ s ∈ Finset.univ.erase t, lens s + lens t = ∑ s : Fin r, lens s :=
    Finset.sum_erase_add Finset.univ lens (Finset.mem_univ t)
  unfold prefixSum; omega

lemma exists_unique_block {r : ℕ} (lens : Fin r → ℕ) (idx : ℕ) (hidx : idx < ∑ t : Fin r, lens t) :
    ∃ t : Fin r, ∃ j : ℕ, j < lens t ∧ idx = prefixSum lens t + j := by
  have hex : ∃ t : Fin r, prefixSum lens t ≤ idx := by
    have hr : 0 < r := by
      by_contra h0; have hr0 : r = 0 := by omega; subst hr0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.not_lt_zero] at hidx
    exact ⟨⟨0, hr⟩, by simp [prefixSum]⟩
  classical
  let S := Finset.univ.filter (fun t : Fin r => prefixSum lens t ≤ idx)
  have hSne : S.Nonempty := by rcases hex with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t := S.max' hSne
  have ht_le : prefixSum lens t ≤ idx := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  refine ⟨t, idx - prefixSum lens t, ?_, by omega⟩
  by_cases hlast : t.1 + 1 < r
  · let t' : Fin r := ⟨t.1 + 1, hlast⟩
    have ht'_not : t' ∉ S := fun hmem => by
      have hle : t'.1 ≤ t.1 := Finset.le_max' S t' hmem
      have : t'.1 = t.1 + 1 := rfl
      omega
    have ht'_gt : idx < prefixSum lens t' := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht'_not; exact ht'_not
    have hstep : prefixSum lens t' = prefixSum lens t + lens t := by
      unfold prefixSum
      have hfilt : Finset.univ.filter (fun s : Fin r => s.1 < t'.1) =
          insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, t', Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]
      exact Nat.add_comm _ _
    omega
  · have hfilt : Finset.univ = insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
      have hs := s.isLt; omega
    have htot : ∑ s : Fin r, lens s = prefixSum lens t + lens t := by
      unfold prefixSum; conv_lhs => rw [hfilt]
      rw [Finset.sum_insert (by simp)]
      exact Nat.add_comm _ _
    omega

lemma prefixSum_step {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) (h : t.1 + 1 < r) :
    prefixSum lens ⟨t.1 + 1, h⟩ = prefixSum lens t + lens t := by
  unfold prefixSum
  have hfilt : Finset.univ.filter (fun s : Fin r => s.1 < t.1 + 1) =
      insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp)]
  exact Nat.add_comm _ _

lemma prefixSum_last_add {r : ℕ} (lens : Fin r → ℕ) (t : Fin r) (h : ¬ t.1 + 1 < r) :
    prefixSum lens t + lens t = ∑ s : Fin r, lens s := by
  unfold prefixSum
  have hfilt : Finset.univ = insert t (Finset.univ.filter (fun s : Fin r => s.1 < t.1)) := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have hs := s.isLt; omega
  conv_rhs => rw [hfilt]
  rw [Finset.sum_insert (by simp)]
  exact Nat.add_comm _ _

lemma prefixSum_strictMono {r : ℕ} (lens : Fin r → ℕ) (t1 t2 : Fin r) (h : t1.1 < t2.1) :
    prefixSum lens t1 + lens t1 ≤ prefixSum lens t2 := by
  unfold prefixSum
  have hsub : insert t1 (Finset.univ.filter (fun s : Fin r => s.1 < t1.1)) ⊆
      Finset.univ.filter (fun s : Fin r => s.1 < t2.1) := by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rcases hs with rfl | hs; exact h; omega
  have hle := Finset.sum_le_sum_of_subset (f := lens) hsub
  rw [Finset.sum_insert (by simp)] at hle; omega

/-- Theorem 7: Exact Simple-Cycle Lifting Theorem. -/
theorem factor_cycle_lift_simple {ι : Type*} {k : ℕ} (G : FactorGraph ι k)
    (r : ℕ) (hr : 2 ≤ r)
    (cyc : Fin r → ι) (hcyc : Function.Injective cyc)
    (pin qout : Fin r → Fin k) (hpq : ∀ t, pin t ≠ qout t)
    (hmatch : ∀ t : Fin r,
      G.M (cyc t, qout t) = (cyc ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩,
                             pin ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (dir : Fin r → Bool) :
    HasSimpleCycle G.toSimpleGraph
      (∑ t : Fin r, arcStepLen k (cwDist k (pin t) (qout t)) (dir t)) := by
  classical
  let lens : Fin r → ℕ := fun t => arcStepLen k (cwDist k (pin t) (qout t)) (dir t)
  let L := ∑ t : Fin r, lens t
  have hlen_ge2 : ∀ t, 2 ≤ lens t := fun t => by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t)
    simp only [lens, arcStepLen]; cases dir t <;> simp <;> omega
  have hlen_le : ∀ t, lens t ≤ k := fun t => by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t)
    simp only [lens, arcStepLen]; cases dir t <;> simp <;> omega
  have hL_ge : 3 ≤ L := by
    have h0 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hle := Finset.sum_le_sum_of_subset (f := lens) (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin r)))
    rw [Finset.sum_pair h0] at hle
    have := hlen_ge2 ⟨0, by omega⟩; have := hlen_ge2 ⟨1, by omega⟩; omega
  have hk0 : 0 < k := by have := G.hk; omega
  let blk : Fin L → Fin r := fun idx => (exists_unique_block lens idx.1 idx.isLt).choose
  let off : Fin L → ℕ := fun idx => (exists_unique_block lens idx.1 idx.isLt).choose_spec.choose
  have hblk_spec : ∀ idx : Fin L, off idx < lens (blk idx) ∧ idx.1 = prefixSum lens (blk idx) + off idx :=
    fun idx => (exists_unique_block lens idx.1 idx.isLt).choose_spec.choose_spec
  let w : Fin L → ι × Fin k := fun idx =>
    (cyc (blk idx), arcVertex k hk0 (pin (blk idx)) (dir (blk idx)) (off idx))
  have huniq : ∀ (idx : Fin L) (t : Fin r) (j : ℕ),
      j < lens t → idx.1 = prefixSum lens t + j → blk idx = t ∧ off idx = j := by
    intro idx t j hj heq; have ⟨ho, hidx⟩ := hblk_spec idx
    have hbt : blk idx = t := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := prefixSum_strictMono lens (blk idx) t hlt; omega
      · have := prefixSum_strictMono lens t (blk idx) hgt; omega
    subst hbt; exact ⟨rfl, by omega⟩
  refine ⟨hL_ge, w, ?_, ?_⟩
  · intro i1 i2 heq
    have hbt : blk i1 = blk i2 := hcyc (congrArg Prod.fst heq)
    have h2 : arcVertex k hk0 (pin (blk i1)) (dir (blk i1)) (off i1) =
              arcVertex k hk0 (pin (blk i1)) (dir (blk i1)) (off i2) := by
      simpa [w, hbt] using congrArg Prod.snd heq
    have hoff := arcVertex_inj k hk0 _ _ _ _
      (lt_of_lt_of_le (hblk_spec i1).1 (hlen_le _)) (lt_of_lt_of_le (hblk_spec i2).1 (hlen_le _)) h2
    apply Fin.ext; rw [(hblk_spec i1).2, (hblk_spec i2).2, hbt, hoff]
  · intro idx
    have ⟨ho, hidx⟩ := hblk_spec idx
    let idx' : Fin L := ⟨(idx.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    by_cases hj_last : off idx + 1 < lens (blk idx)
    · have hltL : idx.1 + 1 < L := by
        have := prefixSum_lt_total lens (blk idx) (off idx + 1) hj_last; omega
      have ⟨hb', ho'⟩ := huniq idx' (blk idx) (off idx + 1) hj_last (by simp only [idx', Nat.mod_eq_of_lt hltL]; omega)
      show G.toSimpleGraph.Adj (w idx) (w idx'); simp only [w, hb', ho']
      exact arcVertex_adj_step G (cyc (blk idx)) (pin (blk idx)) (dir (blk idx)) (off idx)
    · have hj_eq : off idx = lens (blk idx) - 1 := by omega
      have h_at_q : arcVertex k hk0 (pin (blk idx)) (dir (blk idx)) (off idx) = qout (blk idx) := by
        have : off idx = if dir (blk idx) then k - cwDist k (pin (blk idx)) (qout (blk idx))
                          else cwDist k (pin (blk idx)) (qout (blk idx)) := by
          simp only [hj_eq, lens, arcStepLen]; cases dir (blk idx) <;> simp
        rw [this]; exact arcVertex_end k hk0 (pin (blk idx)) (qout (blk idx)) (hpq (blk idx)) (dir (blk idx))
      let t' : Fin r := ⟨((blk idx).1 + 1) % r, Nat.mod_lt _ (by omega)⟩
      have hmod' : idx'.1 = prefixSum lens t' + 0 := by
        by_cases ht_last : (blk idx).1 + 1 < r
        · have ht'eq : t' = ⟨(blk idx).1 + 1, ht_last⟩ := by simp only [t', Nat.mod_eq_of_lt ht_last]
          have hstep := prefixSum_step lens (blk idx) ht_last
          have hltL : idx.1 + 1 < L := by
            have := prefixSum_lt_total lens ⟨(blk idx).1 + 1, ht_last⟩ 0
              (by have := hlen_ge2 ⟨(blk idx).1 + 1, ht_last⟩; omega)
            omega
          simp only [idx', Nat.mod_eq_of_lt hltL, ht'eq, hstep]; omega
        · have ht_val : (blk idx).1 + 1 = r := by have := (blk idx).isLt; omega
          have ht'eq : t' = ⟨0, by omega⟩ := by simp only [t', ht_val, Nat.mod_self]
          have hlast := prefixSum_last_add lens (blk idx) ht_last
          have hidx_eq : idx.1 + 1 = L := by omega
          simp only [idx', hidx_eq, Nat.mod_self, ht'eq, prefixSum]; simp
      have ⟨hb', ho'⟩ := huniq idx' t' 0 (by have := hlen_ge2 t'; omega) hmod'
      show G.toSimpleGraph.Adj (w idx) (w idx'); right
      simp only [w, hb', ho', arcVertex_zero]
      rw [h_at_q]; exact hmatch (blk idx)

/-- Theorem 8: Every simple cycle in a bipartite graph has even length. -/
theorem bipartite_cycle_even {V : Type*} (G : SimpleGraph V) (hbip : IsBipartite G)
    (L : ℕ) (hcyc : HasSimpleCycle G L) : Even L := by
  rcases hbip with ⟨col, hcol⟩; rcases hcyc with ⟨hL, w, _, hadj⟩
  have hstep : ∀ n (hn : n < L),
      col (w ⟨n, hn⟩) = (if Even n then col (w ⟨0, by omega⟩) else !(col (w ⟨0, by omega⟩))) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn; have hprev := ih (by omega)
      have hne : col (w ⟨n, by omega⟩) ≠ col (w ⟨n + 1, hn⟩) := by
        simpa [Nat.mod_eq_of_lt hn] using hcol _ _ (hadj ⟨n, by omega⟩)
      rw [hprev] at hne
      by_cases hev : Even n
      · have hodd : ¬ Even (n + 1) := by rcases hev with ⟨m, rfl⟩; intro ⟨m', hm'⟩; omega
        simp only [hev, ↓reduceIte] at hne; simp only [hodd, ↓reduceIte]
        cases h0 : col (w ⟨0, by omega⟩) <;> cases h1 : col (w ⟨n + 1, hn⟩) <;> simp_all
      · have hev' : Even (n + 1) := by
          rcases Nat.even_or_odd n with h | ⟨m, rfl⟩; exact absurd h hev; exact ⟨m + 1, by omega⟩
        simp only [hev, ↓reduceIte] at hne; simp only [hev', ↓reduceIte]
        cases h0 : col (w ⟨0, by omega⟩) <;> cases h1 : col (w ⟨n + 1, hn⟩) <;> simp_all
  have hlast := hstep (L - 1) (by omega)
  have hmod : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
  have hne : col (w ⟨L - 1, by omega⟩) ≠ col (w ⟨0, by omega⟩) := by
    simpa [hmod] using hcol _ _ (hadj ⟨L - 1, by omega⟩)
  rw [hlast] at hne; by_contra hodd
  have hev_prev : Even (L - 1) := by
    rcases Nat.even_or_odd L with h | ⟨m, rfl⟩; exact absurd h hodd; exact ⟨m, by omega⟩
  simp [hev_prev] at hne

/-- Theorem 9: Global Minimal First-Return Extraction on any finite type `ι`. -/
theorem first_return_minimal {ι : Type*} [Fintype ι] (f : ℕ → ι) :
    ∃ i j : ℕ, i < j ∧ f i = f j ∧ ∀ a b, a < b → b < j → f a ≠ f b := by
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
  exact ⟨i, j, hij, hfeq, fun a b hab hbj hfab => Nat.find_min hcoll hbj ⟨a, hab, hfab⟩⟩

/-- Generic history-aware walk builder on `ℕ` via `List α` (no `Nat.strongRecOn` needed!). -/
def histWalk {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) : ℕ → List α
  | 0 => [init]
  | n + 1 =>
    let prev := histWalk init step n
    prev ++ [step (fun s => prev.getD s init) n]

lemma histWalk_length {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) (n : ℕ) :
    (histWalk init step n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [histWalk, ih]

lemma histWalk_prefix {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) :
    ∀ m n, m ≤ n → ∀ s ≤ m, (histWalk init step m).getD s init = (histWalk init step n).getD s init := by
  intro m n hmn
  induction hmn with
  | refl => intro s _; rfl
  | @step n' hmn' ih =>
    intro s hs
    rw [ih s hs]
    simp only [histWalk]
    have hlt : s < (histWalk init step n').length := by rw [histWalk_length]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

def evalWalk {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) (n : ℕ) : α :=
  (histWalk init step n).getD n init

lemma evalWalk_zero {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) :
    evalWalk init step 0 = init := rfl

lemma evalWalk_succ {α : Type*} (init : α) (step : (ℕ → α) → ℕ → α) (n : ℕ)
    (hlocal : ∀ (f g : ℕ → α), (∀ s ≤ n, f s = g s) → step f n = step g n) :
    evalWalk init step (n + 1) = step (evalWalk init step) n := by
  simp only [evalWalk, histWalk]
  have hlen : (histWalk init step n).length = n + 1 := histWalk_length init step n
  have hget : (histWalk init step n ++ [step (fun s => (histWalk init step n).getD s init) n]).getD (n + 1) init =
      step (fun s => (histWalk init step n).getD s init) n := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (histWalk init step n).length ≤ n + 1), hlen]
  rw [hget]
  apply hlocal
  intro s hs
  exact (histWalk_prefix init step s n hs s le_rfl).symm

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
    apply Finset.sum_congr rfl; intro t _
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t)
    simp only [dir, arcStepLen, minDist]
    by_cases h : cwDist k (pin t) (qout t) ≤ k - cwDist k (pin t) (qout t)
    · simp only [h, ↓reduceIte, min_eq_left h]; by_cases ht : t ∈ S <;> simp [ht]
    · simp only [h, ↓reduceIte, min_eq_right (by omega : k - cwDist k (pin t) (qout t) ≤ cwDist k (pin t) (qout t))]
      by_cases ht : t ∈ S <;> simp [ht] <;> omega
  rw [← hsum]; exact factor_cycle_lift_simple G r hr cyc hcyc pin qout hpq hmatch dir

lemma chord_gives_short_cycle {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (c : ι) (p : Fin k)
    (hchord : (G.M (c, p)).1 = c) :
    HasSimpleCycle G.toSimpleGraph (minDist k p (G.M (c, p)).2 + 1) := by
  generalize hq_eq : (G.M (c, p)).2 = q
  have hMq : G.M (c, p) = (c, q) := Prod.ext hchord hq_eq
  have hpq : p ≠ q := fun h => G.M_no_fix (c, p) (by rw [hMq, h])
  have hnot_adj := G.M_no_cycle_edge c p
  have hnot1 : q ≠ nextPort k (by have := G.hk; omega) p := by
    rcases hnot_adj with ⟨h1, _⟩ | h2
    · intro heq; exact h1 (by rw [hMq, heq])
    · exact absurd hchord h2
  have hnot2 : p ≠ nextPort k (by have := G.hk; omega) q := by
    rcases hnot_adj with ⟨_, h1⟩ | h2
    · intro heq; exact h1 (by rw [hq_eq, ← heq])
    · exact absurd hchord h2
  have ⟨hpos, hlt⟩ := cwDist_pos_lt p q hpq
  have hd_ge2 : 2 ≤ minDist k p q := by
    have hp := p.isLt; have hq := q.isLt
    have h1 : q.1 ≠ (p.1 + 1) % k := fun h => hnot1 (Fin.ext h)
    have h2 : p.1 ≠ (q.1 + 1) % k := fun h => hnot2 (Fin.ext h)
    simp only [minDist, cwDist] at hpos hlt ⊢
    have hne1 : (q.1 + k - p.1) % k ≠ 1 := by
      intro heq; apply h1
      by_cases hle : p.1 ≤ q.1
      · rw [mod_sub_of_ge (by omega) (by omega)] at heq
        have hqeq : q.1 = p.1 + 1 := by omega
        rw [hqeq, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)] at heq
        have hpeq : p.1 = k - 1 := by omega
        have hq0 : q.1 = 0 := by omega
        rw [hpeq, hq0, show k - 1 + 1 = k by omega, Nat.mod_self]
    have hnek1 : (q.1 + k - p.1) % k ≠ k - 1 := by
      intro heq; apply h2
      by_cases hle : p.1 ≤ q.1
      · rw [mod_sub_of_ge (by omega) (by omega)] at heq
        have hp0 : p.1 = 0 := by omega
        have hqk : q.1 = k - 1 := by omega
        rw [hp0, hqk, show k - 1 + 1 = k by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega)] at heq
        have hpeq : p.1 = q.1 + 1 := by omega
        rw [hpeq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hk0 : 0 < k := by have := G.hk; omega
  let L := minDist k p q + 1
  let dir : Bool := decide (¬ cwDist k p q ≤ k - cwDist k p q)
  have hlen : (if dir then k - cwDist k p q else cwDist k p q) = minDist k p q := by
    simp only [dir, minDist]
    by_cases h : cwDist k p q ≤ k - cwDist k p q
    · simp [h]
    · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
      exact (min_eq_right (by omega)).symm
  have hL_le : minDist k p q < k := by simp only [minDist]; omega
  refine ⟨by omega, fun j : Fin L => (c, arcVertex k hk0 p dir j.1), ?_, ?_⟩
  · intro j1 j2 heq
    exact Fin.ext (arcVertex_inj k hk0 p dir j1.1 j2.1 (by omega) (by omega) (congrArg Prod.snd heq))
  · intro j
    by_cases hj : j.1 + 1 < L
    · have hmod : (j.1 + 1) % L = j.1 + 1 := Nat.mod_eq_of_lt hj
      change G.toSimpleGraph.Adj (c, arcVertex k hk0 p dir j.1) (c, arcVertex k hk0 p dir ((j.1 + 1) % L))
      rw [hmod]; exact arcVertex_adj_step G c p dir j.1
    · have hj_eq : j.1 = minDist k p q := by omega
      have hmod : (j.1 + 1) % L = 0 := by rw [show j.1 + 1 = L by omega, Nat.mod_self]
      change G.toSimpleGraph.Adj (c, arcVertex k hk0 p dir j.1) (c, arcVertex k hk0 p dir ((j.1 + 1) % L))
      rw [hmod, arcVertex_zero, hj_eq,
          show arcVertex k hk0 p dir (minDist k p q) = q by rw [← hlen]; exact arcVertex_end k hk0 p q hpq dir]
      right; rw [← hMq, G.M_invol]

lemma girth_no_chord {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (hk4 : 4 ≤ k)
    (hgirth : HasGirthAtLeast G.toSimpleGraph k) (c : ι) (p : Fin k) :
    (G.M (c, p)).1 ≠ c := by
  intro hchord
  have hle := hgirth _ (chord_gives_short_cycle G c p hchord)
  have hd : minDist k p (G.M (c, p)).2 ≤ k / 2 := by simp only [minDist]; omega
  omega

lemma count_mod_window (start m p rem : ℕ) (hp : 0 < p) (hrem : rem < p) :
    let cnt := ((Finset.range m).filter (fun i => (start + i) % p = rem)).card
    m / p ≤ cnt ∧ cnt ≤ m / p + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < p
    · have hdiv : m / p = 0 := Nat.div_eq_of_lt hlt
      have hle1 : ((Finset.range m).filter (fun i => (start + i) % p = rem)).card ≤ 1 := by
        apply Finset.card_le_one.mpr; intro i hi j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        have h1 : (start + i) % p = (start + j) % p := hi.2.trans hj.2.symm
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hd : (j - i) % p = 0 := by omega
          rw [Nat.mod_eq_of_lt (by omega)] at hd; omega
        · have hd : (i - j) % p = 0 := by omega
          rw [Nat.mod_eq_of_lt (by omega)] at hd; omega
      omega
    · obtain ⟨h1, h2⟩ := ih (m - p) (by omega)
      have hunion : Finset.range m = Finset.range (m - p) ∪ Finset.Ico (m - p) m := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint ((Finset.range (m - p)).filter (fun i => (start + i) % p = rem))
                            ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hblock : ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)).card = 1 := by
        have hle1 : ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)).card ≤ 1 := by
          apply Finset.card_le_one.mpr; intro i hi j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hi hj
          have h1 : (start + i) % p = (start + j) % p := hi.2.trans hj.2.symm
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have hd : (j - i) % p = 0 := by omega
            rw [Nat.mod_eq_of_lt (by omega)] at hd; omega
          · have hd : (i - j) % p = 0 := by omega
            rw [Nat.mod_eq_of_lt (by omega)] at hd; omega
        have hge1 : 1 ≤ ((Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem)).card := by
          let i0 := (m - p) + (rem + p - (start + (m - p)) % p) % p
          have hmem : i0 ∈ (Finset.Ico (m - p) m).filter (fun i => (start + i) % p = rem) := by
            simp only [Finset.mem_filter, Finset.mem_Ico, i0]
            have hmodlt : (rem + p - (start + (m - p)) % p) % p < p := Nat.mod_lt _ hp
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hstep : (start + (m - p)) % p < p := Nat.mod_lt _ hp
            have hadd : (start + (m - p + (rem + p - (start + (m - p)) % p) % p)) % p =
                        ((start + (m - p)) % p + (rem + p - (start + (m - p)) % p) % p) % p := by
              rw [← Nat.add_assoc, Nat.add_mod]
            rw [hadd, Nat.mod_add_mod,
                show (start + (m - p)) % p + (rem + p - (start + (m - p)) % p) = rem + p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
          exact Finset.card_pos.mpr ⟨i0, hmem⟩
        omega
      have hcard : ((Finset.range m).filter (fun i => (start + i) % p = rem)).card =
          ((Finset.range (m - p)).filter (fun i => (start + i) % p = rem)).card + 1 := by
        rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hblock]
      have hdiv : m / p = (m - p) / p + 1 := by
        conv_lhs => rw [show m = (m - p) + p by omega]
        exact Nat.add_div_right (m - p) hp
      omega

/-! ### Section 4: THEOREM 1 — Unconditional Closure of ALL Cubic `C_5`-Factor Graphs -/

/-- Theorem 10: A chord inside any `C_5` creates a `C_4`. -/
theorem c5_no_chord {ι : Type*} (G : FactorGraph ι 5) (c : ι) (p : Fin 5)
    (hchord : (G.M (c, p)).1 = c) : HasSimpleCycle G.toSimpleGraph 4 := by
  generalize hq_eq : (G.M (c, p)).2 = q
  have hMq : G.M (c, p) = (c, q) := Prod.ext hchord hq_eq
  have hpq : p ≠ q := fun h => G.M_no_fix (c, p) (by rw [hMq, h])
  have hnot_adj := G.M_no_cycle_edge c p
  have hnot1 : q ≠ nextPort 5 (by omega) p := by
    rcases hnot_adj with ⟨h1, _⟩ | h2; intro heq; exact h1 (by rw [hMq, heq]); exact absurd hchord h2
  have hnot2 : p ≠ nextPort 5 (by omega) q := by
    rcases hnot_adj with ⟨_, h1⟩ | h2; intro heq; exact h1 (by rw [hq_eq, ← heq]); exact absurd hchord h2
  have hcw := cwDist_pos_lt p q hpq
  have hcw23 : cwDist 5 p q = 2 ∨ cwDist 5 p q = 3 := by
    have hp := p.isLt; have hq := q.isLt
    have h1 : q.1 ≠ (p.1 + 1) % 5 := fun h => hnot1 (Fin.ext h)
    have h2 : p.1 ≠ (q.1 + 1) % 5 := fun h => hnot2 (Fin.ext h)
    simp only [cwDist] at hcw ⊢; omega
  let dir : Bool := decide (cwDist 5 p q = 2)
  have hlen3 : (if dir then 5 - cwDist 5 p q else cwDist 5 p q) = 3 := by
    rcases hcw23 with h | h <;> simp [dir, h]
  refine ⟨by omega, fun j : Fin 4 => (c, arcVertex 5 (by omega) p dir j.1), ?_, ?_⟩
  · intro j1 j2 heq
    exact Fin.ext (arcVertex_inj 5 (by omega) p dir j1.1 j2.1 (by omega) (by omega) (congrArg Prod.snd heq))
  · intro j
    by_cases hj : j.1 < 3
    · have hmod : (j.1 + 1) % 4 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      change G.toSimpleGraph.Adj (c, arcVertex 5 (by omega) p dir j.1) (c, arcVertex 5 (by omega) p dir ((j.1 + 1) % 4))
      rw [hmod]; exact arcVertex_adj_step G c p dir j.1
    · have hj3 : j.1 = 3 := by omega
      have hmod : (j.1 + 1) % 4 = 0 := by rw [hj3]; decide
      change G.toSimpleGraph.Adj (c, arcVertex 5 (by omega) p dir j.1) (c, arcVertex 5 (by omega) p dir ((j.1 + 1) % 4))
      rw [hmod, arcVertex_zero, hj3,
          show arcVertex 5 (by omega) p dir 3 = q by rw [← hlen3]; exact arcVertex_end 5 (by omega) p q hpq dir]
      right; rw [← hMq, G.M_invol]

/-- Theorem 11: Any parallel edge between two `C_5`'s unconditionally forces `C_4` or `C_8`. -/
theorem c5_no_parallel {ι : Type*} (G : FactorGraph ι 5) (c1 c2 : ι) (hne : c1 ≠ c2)
    (p1 q1 p2 q2 : Fin 5) (hpq1 : p1 ≠ q1) (hpq2 : p2 ≠ q2)
    (hm1 : G.M (c1, q1) = (c2, p2)) (hm2 : G.M (c2, q2) = (c1, p1)) :
    HasDyadicCycle G.toSimpleGraph := by
  let cyc : Fin 2 → ι := ![c1, c2]
  have hcyc : Function.Injective cyc := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [cyc]
  let pin : Fin 2 → Fin 5 := ![p1, p2]; let qout : Fin 2 → Fin 5 := ![q1, q2]
  have hpq : ∀ t, pin t ≠ qout t := fun t => by fin_cases t <;> assumption
  have hmatch : ∀ t : Fin 2, G.M (cyc t, qout t) =
      (cyc ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩, pin ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩) :=
    fun t => by fin_cases t <;> simpa [cyc, pin, qout]
  have hd1 : minDist 5 p1 q1 = 1 ∨ minDist 5 p1 q1 = 2 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt p1 q1 hpq1; simp only [minDist]; omega
  have hd2 : minDist 5 p2 q2 = 1 ∨ minDist 5 p2 q2 = 2 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt p2 q2 hpq2; simp only [minDist]; omega
  rcases hd1 with d1 | d1 <;> rcases hd2 with d2 | d2
  · refine ⟨2, le_rfl, ?_⟩; convert lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch ∅ using 1
    simp [Fin.sum_univ_two, pin, qout, d1, d2]
  · refine ⟨3, by omega, ?_⟩; convert lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch {0} using 1
    simp [Fin.sum_univ_two, pin, qout, d1, d2]
  · refine ⟨3, by omega, ?_⟩; convert lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch {1} using 1
    simp [Fin.sum_univ_two, pin, qout, d1, d2]
  · refine ⟨3, by omega, ?_⟩; convert lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch Finset.univ using 1
    simp [Fin.sum_univ_two, pin, qout, d1, d2]

/-- Theorem 12: Any simple 4-cycle in the quotient `H = G / F` of a `C_5`-factor forces `C_8` or `C_16`. -/
theorem c5_no_quotient_c4 {ι : Type*} (G : FactorGraph ι 5)
    (cyc : Fin 4 → ι) (hcyc : Function.Injective cyc)
    (pin qout : Fin 4 → Fin 5) (hpq : ∀ t, pin t ≠ qout t)
    (hmatch : ∀ t : Fin 4, G.M (cyc t, qout t) =
      (cyc ⟨(t.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩, pin ⟨(t.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩)) :
    HasDyadicCycle G.toSimpleGraph := by
  classical
  let d : Fin 4 → ℕ := fun t => minDist 5 (pin t) (qout t)
  have hd : ∀ t, d t = 1 ∨ d t = 2 := fun t => by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t); simp only [d, minDist]; omega
  let A := Finset.univ.filter (fun t : Fin 4 => d t = 1)
  let B := Finset.univ.filter (fun t : Fin 4 => d t = 2)
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun t htA htB => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at htA htB; omega
  have hAB_union : A ∪ B = Finset.univ := by
    ext t; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hd t
  have hcard : A.card + B.card = 4 := by rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]; simp
  have hlift_xy : ∀ x ≤ A.card, ∀ y ≤ B.card,
      HasSimpleCycle G.toSimpleGraph (2 * A.card + 3 * B.card + 3 * x + y) := by
    intro x hx y hy
    obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
    obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
    convert lift_from_subset_choices G 4 (by omega) cyc hcyc pin qout hpq hmatch (Ax ∪ By) using 1
    rw [← hAB_union, Finset.sum_union hAB_disj]
    have hsumA : ∑ t ∈ A, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) = 2 * A.card + 3 * x := by
      have h1 : ∑ t ∈ A, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) = ∑ t ∈ A, (2 + if t ∈ Ax then 3 else 0) := by
        apply Finset.sum_congr rfl; intro t ht
        have hdt : d t = 1 := (Finset.mem_filter.mp ht).2
        have hnotB : t ∉ By := fun h => Finset.disjoint_left.mp hAB_disj ht (hBy_sub h)
        by_cases htx : t ∈ Ax <;> simp [htx, hnotB, hdt]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAx_sub, Finset.sum_const, smul_eq_mul, hAx_card]; ring
    have hsumB : ∑ t ∈ B, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) = 3 * B.card + y := by
      have h1 : ∑ t ∈ B, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) = ∑ t ∈ B, (3 + if t ∈ By then 1 else 0) := by
        apply Finset.sum_congr rfl; intro t ht
        have hdt : d t = 2 := (Finset.mem_filter.mp ht).2
        have hnotA : t ∉ Ax := fun h => Finset.disjoint_left.mp hAB_disj (hAx_sub h) ht
        by_cases hty : t ∈ By <;> simp [hty, hnotA, hdt]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBy_sub, Finset.sum_const, smul_eq_mul, hBy_card]; ring
    change 2 * A.card + 3 * B.card + 3 * x + y =
      (∑ t ∈ A, if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) + (∑ t ∈ B, if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1)
    rw [hsumA, hsumB]; ring
  have hAc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  rcases hAc with h | h | h | h | h
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 0 (by omega) 4 (by omega) using 1; omega
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 1 (by omega) 2 (by omega) using 1; omega
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 2 (by omega) 0 (by omega) using 1; omega
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 2 (by omega) 1 (by omega) using 1; omega
  · refine ⟨3, by omega, ?_⟩; convert hlift_xy 0 (by omega) 0 (by omega) using 1; omega

def schedC5 (t : ℕ) : ℕ := if t % 4 = 3 then 2 else 1

/-- Theorem 13: `[1, 1, 1, 2]` lift spectrum on `C_5` hits a power of 2 for all `r ≥ 2, r ≠ 3, 5`. -/
theorem c5_schedule_1112_dyadic_all_r (a b c : ℕ)
    (hc : c = 1 ∨ c = 2)
    (hab_bal : 3 * b ≤ a + 3 ∧ a ≤ 3 * b + 3)
    (hr_ne3 : a + b + 1 ≠ 3) (hr_ne5 : a + b + 1 ≠ 5) (hr_ge2 : 1 ≤ a + b) :
    ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * a + 3 * b + (c + 1) + 3 * x + y + (5 - 2 * c) * z = 2 ^ e := by
  by_cases hb5 : 5 ≤ b
  · let Lmin := 2 * a + 3 * b + (c + 1); let Lmax := 5 * a + 4 * b + (6 - c)
    obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) (by omega)
    by_cases hle : 2 ^ e - Lmin ≤ 3 * a + b
    · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (2 ^ e - Lmin) (by omega) hle
      exact ⟨x, hx, y, hy, 0, by omega, e, he, by omega⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (2 ^ e - Lmin - (5 - 2 * c)) (by omega) (by omega)
      exact ⟨x, hx, y, hy, 1, le_rfl, e, he, by omega⟩
  · by_cases hb2 : 2 ≤ b
    · let Lmin := 2 * a + 3 * b + (c + 1); let Lmax := 5 * a + 4 * b + (6 - c)
      have hhit : (Lmin ≤ 16 ∧ 16 ≤ Lmax) ∨ (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by omega
      have hsolve : ∀ e, 2 ≤ e → Lmin ≤ 2 ^ e → 2 ^ e ≤ Lmax →
          ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧ Lmin + 3 * x + y + (5 - 2 * c) * z = 2 ^ e' := by
        intro e he h1 h2
        by_cases hle : 2 ^ e - Lmin ≤ 3 * a + b
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (2 ^ e - Lmin) hb2 hle
          exact ⟨x, hx, y, hy, 0, by omega, e, he, by omega⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (2 ^ e - Lmin - (5 - 2 * c)) hb2 (by omega)
          exact ⟨x, hx, y, hy, 1, le_rfl, e, he, by omega⟩
      rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsolve 4 (by omega) h1 h2
      · exact hsolve 5 (by omega) h1 h2
      · exact hsolve 6 (by omega) h1 h2
    · have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl <;> rcases hc with rfl | rfl
      · have ha : a = 1 ∨ a = 3 := by omega
        rcases ha with rfl | rfl
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 2, by omega, by omega⟩
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 3, by omega, by omega⟩
      · have ha : a = 1 ∨ a = 3 := by omega
        rcases ha with rfl | rfl
        · exact ⟨1, by omega, 0, by omega, 0, by omega, 3, by omega, by omega⟩
        · exact ⟨2, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      · have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, 0, by omega, 1, by omega, 3, by omega, by omega⟩
        · exact ⟨0, by omega, 1, by omega, 0, by omega, 3, by omega, by omega⟩
        · exact ⟨1, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
        · exact ⟨1, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨4, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      · have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, 1, by omega, 1, by omega, 3, by omega, by omega⟩
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 3, by omega, by omega⟩
        · exact ⟨2, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨0, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨4, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩

/-- MAIN THEOREM 14: Unconditional Closure of ALL Cubic `C_5`-Factor Graphs (Unbounded `n`). -/
theorem erdos_gyarfas_c5_factor {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : FactorGraph ι 5) : HasDyadicCycle G.toSimpleGraph := by
  classical
  by_contra hno
  have hno_chord : ∀ c p, (G.M (c, p)).1 ≠ c := fun c p hc => hno ⟨2, le_rfl, c5_no_chord G c p hc⟩
  have hno_par : ∀ c1 c2 p1 q1, p1 ≠ q1 → (G.M (c1, p1)).1 = c2 → (G.M (c1, q1)).1 ≠ c2 := by
    intro c1 c2 p1 q1 hpq hm1 hm2
    have hcne : c1 ≠ c2 := fun h => hno_chord c1 p1 (by rw [hm1, h])
    let p2 := (G.M (c1, q1)).2; let q2 := (G.M (c1, p1)).2
    have h1 : G.M (c1, q1) = (c2, p2) := Prod.ext hm2 rfl
    have hMp1 : G.M (c1, p1) = (c2, q2) := Prod.ext hm1 rfl
    have h2 : G.M (c2, q2) = (c1, p1) := by rw [← hMp1, G.M_invol]
    have hpq2 : p2 ≠ q2 := fun heq => by
      have hmeq : G.M (c1, q1) = G.M (c1, p1) := by rw [h1, hMp1, heq]
      have hpeq : (c1, q1) = (c1, p1) := by simpa [G.M_invol] using congrArg G.M hmeq
      exact hpq (congrArg Prod.snd hpeq).symm
    exact hno (c5_no_parallel G c1 c2 hcne p1 q1 p2 q2 hpq hpq2 h1 h2)
  let c0 : ι := Classical.arbitrary ι; let p0 : Fin 5 := ⟨0, by omega⟩
  let chooseQ : (ℕ → ι × Fin 5) → ℕ → Fin 5 := fun hist t =>
    let cur := hist t; let o := schedC5 t
    let qp := addPort 5 (by omega) cur.2 o; let qm := subPort 5 (by omega) cur.2 o
    let cp := (G.M (cur.1, qp)).1
    if (2 ≤ t ∧ cp = (hist (t - 2)).1) ∨ (4 ≤ t ∧ cp = (hist (t - 4)).1) then qm else qp
  let stepW : (ℕ → ι × Fin 5) → ℕ → ι × Fin 5 := fun hist t =>
    G.M ((hist t).1, chooseQ hist t)
  let walk : ℕ → ι × Fin 5 := evalWalk (c0, p0) stepW
  let walkQ : ℕ → Fin 5 := fun t => chooseQ walk t
  have hwalk_succ : ∀ t, walk (t + 1) = G.M ((walk t).1, walkQ t) := fun t =>
    evalWalk_succ (c0, p0) stepW t fun f g hfg => by
      simp only [stepW, chooseQ, hfg t le_rfl]
      by_cases ht2 : 2 ≤ t <;> by_cases ht4 : 4 ≤ t
      · rw [hfg (t - 2) (by omega), hfg (t - 4) (by omega)]
      · simp [ht2, ht4, hfg (t - 2) (by omega)]
      · simp [ht2, ht4, hfg (t - 4) (by omega)]
      · simp [ht2, ht4]
  have hwalk_dist : ∀ t, minDist 5 (walk t).2 (walkQ t) = schedC5 t := by
    intro t
    have ho : schedC5 t = 1 ∨ schedC5 t = 2 := by simp only [schedC5]; split_ifs <;> omega
    have hqp : minDist 5 (walk t).2 (addPort 5 (by omega) (walk t).2 (schedC5 t)) = schedC5 t := by
      have hp := (walk t).2.isLt; rcases ho with h | h <;> simp [minDist, cwDist, addPort, h] <;> omega
    have hqm : minDist 5 (walk t).2 (subPort 5 (by omega) (walk t).2 (schedC5 t)) = schedC5 t := by
      have hp := (walk t).2.isLt; rcases ho with h | h <;> simp [minDist, cwDist, subPort, h] <;> omega
    simp only [walkQ, chooseQ]; split_ifs <;> assumption
  have hwalk_pq : ∀ t, (walk t).2 ≠ walkQ t := fun t heq => by
    have hd := hwalk_dist t; rw [heq] at hd
    have h0 : minDist 5 (walkQ t) (walkQ t) = 0 := by simp [minDist, cwDist]
    have ho : schedC5 t = 1 ∨ schedC5 t = 2 := by simp only [schedC5]; split_ifs <;> omega
    omega
  obtain ⟨i, j, hij, hfeq, hdist⟩ := first_return_minimal (fun t => (walk t).1)
  let r := j - i
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt; have hr1 : j = i + 1 := by omega
    have hstep := hwalk_succ i; rw [← hr1] at hstep
    exact hno_chord (walk i).1 (walkQ i) (by rw [← hstep]; exact hfeq.symm)
  have hr_ne35 : r ≠ 3 ∧ r ≠ 5 := by
    let t := j - 1; have ht_eq : j = t + 1 := by omega
    have hstep := hwalk_succ t; rw [← ht_eq] at hstep
    let qp := addPort 5 (by omega) (walk t).2 (schedC5 t)
    let qm := subPort 5 (by omega) (walk t).2 (schedC5 t)
    have hqp_ne_qm : qp ≠ qm := by
      intro heq; have hval := congrArg Fin.val heq; have hp := (walk t).2.isLt
      have ho : schedC5 t = 1 ∨ schedC5 t = 2 := by simp only [schedC5]; split_ifs <;> omega
      rcases ho with h | h <;> simp [qp, qm, addPort, subPort, h] at hval <;> omega
    have htargets_ne : (G.M ((walk t).1, qp)).1 ≠ (G.M ((walk t).1, qm)).1 := fun heq =>
      hno_par (walk t).1 _ _ _ hqp_ne_qm rfl heq.symm
    have hbad : r = 3 ∨ r = 5 → False := by
      intro h35
      have hcond : (2 ≤ t ∧ (G.M ((walk t).1, qp)).1 = (walk (t - 2)).1) ∨
                   (4 ≤ t ∧ (G.M ((walk t).1, qp)).1 = (walk (t - 4)).1) := by
        by_contra hnc
        have hqeq : walkQ t = qp := if_neg hnc
        have hcp : (G.M ((walk t).1, qp)).1 = (walk i).1 := by rw [← hqeq, ← hstep]; exact hfeq.symm
        rcases h35 with hr3 | hr5
        · exact hnc (Or.inl ⟨by omega, by rw [hcp]; congr 2; omega⟩)
        · exact hnc (Or.inr ⟨by omega, by rw [hcp]; congr 2; omega⟩)
      have hqeq : walkQ t = qm := if_pos hcond
      have hcm : (G.M ((walk t).1, qm)).1 = (walk i).1 := by rw [← hqeq, ← hstep]; exact hfeq.symm
      have ht4 : 4 ≤ t := by
        rcases h35 with hr3 | hr5
        · rcases hcond with ⟨_, hcp2⟩ | ⟨h4, _⟩
          · exfalso; apply htargets_ne; rw [hcp2, hcm]; congr 2; omega
          · exact h4
        · omega
      have hex_q : ∃ q2 q4 : Fin 5, q2 ≠ q4 ∧
          (G.M ((walk t).1, q2)).1 = (walk (t - 2)).1 ∧ (G.M ((walk t).1, q4)).1 = (walk (t - 4)).1 := by
        rcases h35 with hr3 | hr5
        · rcases hcond with ⟨_, hcp2⟩ | ⟨_, hcp4⟩
          · exfalso; apply htargets_ne; rw [hcp2, hcm]; congr 2; omega
          · exact ⟨qm, qp, hqp_ne_qm.symm, by rw [hcm]; congr 2; omega, hcp4⟩
        · rcases hcond with ⟨_, hcp2⟩ | ⟨_, hcp4⟩
          · exact ⟨qp, qm, hqp_ne_qm, hcp2, by rw [hcm]; congr 2; omega⟩
          · exfalso; apply htargets_ne; rw [hcp4, hcm]; congr 2; omega
      obtain ⟨q2, q4, hq24, hm2, hm4⟩ := hex_q
      let c4 : Fin 4 → ι := ![(walk (t - 4)).1, (walk (t - 3)).1, (walk (t - 2)).1, (walk t).1]
      have hc4_inj : Function.Injective c4 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [c4] at hab ⊢
        · rfl
        · exact absurd hab (hdist (t - 4) (t - 3) (by omega) (by omega))
        · exact absurd hab (hdist (t - 4) (t - 2) (by omega) (by omega))
        · exact absurd hab (hdist (t - 4) t (by omega) (by omega))
        · exact absurd hab.symm (hdist (t - 4) (t - 3) (by omega) (by omega))
        · rfl
        · exact absurd hab (hdist (t - 3) (t - 2) (by omega) (by omega))
        · exact absurd hab (hdist (t - 3) t (by omega) (by omega))
        · exact absurd hab.symm (hdist (t - 4) (t - 2) (by omega) (by omega))
        · exact absurd hab.symm (hdist (t - 3) (t - 2) (by omega) (by omega))
        · rfl
        · exact absurd hab (hdist (t - 2) t (by omega) (by omega))
        · exact absurd hab.symm (hdist (t - 4) t (by omega) (by omega))
        · exact absurd hab.symm (hdist (t - 3) t (by omega) (by omega))
        · exact absurd hab.symm (hdist (t - 2) t (by omega) (by omega))
        · rfl
      let p_at_4 := (G.M ((walk t).1, q4)).2; let p_at_2 := (G.M ((walk t).1, q2)).2
      let pin4 : Fin 4 → Fin 5 := ![p_at_4, (walk (t - 3)).2, (walk (t - 2)).2, q2]
      let qout4 : Fin 4 → Fin 5 := ![walkQ (t - 4), walkQ (t - 3), p_at_2, q4]
      have hpq4 : ∀ s : Fin 4, pin4 s ≠ qout4 s := by
        intro s; fin_cases s
        · intro heq
          have h1 : G.M ((walk (t - 4)).1, walkQ (t - 4)) = ((walk t).1, q4) := by
            rw [← heq]; change G.M ((walk (t - 4)).1, (G.M ((walk t).1, q4)).2) = ((walk t).1, q4)
            rw [← hm4, Prod.mk.eta, G.M_invol]
          have h2 := hwalk_succ (t - 4); rw [show t - 4 + 1 = t - 3 by omega] at h2
          have h3 : (walk (t - 3)).1 = (walk t).1 := by rw [h2]; exact congrArg Prod.fst h1
          exact hdist (t - 3) t (by omega) (by omega) h3
        · exact hwalk_pq (t - 3)
        · intro heq
          have h1 : G.M (walk (t - 2)) = ((walk t).1, q2) := by
            conv_lhs => rw [← Prod.mk.eta (walk (t - 2))]
            rw [heq]; change G.M ((walk (t - 2)).1, (G.M ((walk t).1, q2)).2) = ((walk t).1, q2)
            rw [← hm2, Prod.mk.eta, G.M_invol]
          have h2 := hwalk_succ (t - 3); rw [show t - 3 + 1 = t - 2 by omega] at h2
          have h4 : G.M (walk (t - 2)) = ((walk (t - 3)).1, walkQ (t - 3)) := by rw [h2, G.M_invol]
          have h5 : (walk (t - 3)).1 = (walk t).1 := congrArg Prod.fst (h4.symm.trans h1)
          exact hdist (t - 3) t (by omega) (by omega) h5
        · exact hq24
      have hmatch4 : ∀ s : Fin 4, G.M (c4 s, qout4 s) =
          (c4 ⟨(s.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩, pin4 ⟨(s.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
        intro s; fin_cases s
        · have h := hwalk_succ (t - 4); rw [show t - 4 + 1 = t - 3 by omega] at h; simpa [c4, pin4, qout4] using h.symm
        · have h := hwalk_succ (t - 3); rw [show t - 3 + 1 = t - 2 by omega] at h; simpa [c4, pin4, qout4] using h.symm
        · dsimp [c4, pin4, qout4]
          change G.M ((walk (t - 2)).1, (G.M ((walk t).1, q2)).2) = ((walk t).1, q2)
          rw [← hm2, Prod.mk.eta, G.M_invol]
        · dsimp [c4, pin4, qout4]; exact Prod.ext hm4 rfl
      exact hno (c5_no_quotient_c4 G c4 hc4_inj pin4 qout4 hpq4 hmatch4)
    exact ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
  let cyc : Fin r → ι := fun s => (walk (i + s.1)).1
  have hcyc_inj : Function.Injective cyc := fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hdist (i + a.1) (i + b.1) (by omega) (by omega) hab
    · exact hdist (i + b.1) (i + a.1) (by omega) (by omega) hab.symm
  let pin : Fin r → Fin 5 := fun s => if s.1 = 0 then (walk j).2 else (walk (i + s.1)).2
  let qout : Fin r → Fin 5 := fun s => walkQ (i + s.1)
  have hpq : ∀ s : Fin r, pin s ≠ qout s := by
    intro s; by_cases hs : s.1 = 0
    · simp only [pin, qout, hs, ↓reduceIte, Nat.add_zero]; intro heq
      have h1 : walk (i + 1) = ((walk (j - 1)).1, walkQ (j - 1)) := by
        have h := hwalk_succ (j - 1); rw [show j - 1 + 1 = j by omega] at h
        have hmj : G.M (walk j) = ((walk (j - 1)).1, walkQ (j - 1)) := by rw [h, G.M_invol]
        rw [show walk j = ((walk i).1, walkQ i) from Prod.ext hfeq.symm heq, ← hwalk_succ i] at hmj
        exact hmj
      by_cases hlt : i + 1 < j - 1
      · exact hdist (i + 1) (j - 1) hlt (by omega) (congrArg Prod.fst h1)
      · rw [show j - 1 = i + 1 by omega] at h1; exact hwalk_pq (i + 1) (congrArg Prod.snd h1)
    · simp only [pin, qout, hs, ↓reduceIte]; exact hwalk_pq (i + s.1)
  have hmatch : ∀ s : Fin r, G.M (cyc s, qout s) =
      (cyc ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩, pin ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro s; by_cases hs : s.1 + 1 < r
    · simp only [cyc, pin, qout, Nat.mod_eq_of_lt hs, show s.1 + 1 ≠ 0 by omega, ↓reduceIte]
      have h := hwalk_succ (i + s.1); rw [show i + s.1 + 1 = i + (s.1 + 1) by omega] at h; exact h.symm
    · have hmod : (s.1 + 1) % r = 0 := by rw [show s.1 + 1 = r by omega, Nat.mod_self]
      simp only [cyc, pin, qout, hmod, ↓reduceIte, Nat.add_zero]
      have h := hwalk_succ (i + s.1); rw [show i + s.1 + 1 = j by omega] at h; rw [← h]; exact Prod.ext hfeq.symm rfl
  let s0 : Fin r := ⟨0, by omega⟩
  let ctrl := Finset.univ.filter (fun s : Fin r => s.1 ≠ 0)
  let A := ctrl.filter (fun s : Fin r => schedC5 (i + s.1) = 1)
  let B := ctrl.filter (fun s : Fin r => schedC5 (i + s.1) = 2)
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun s h1 h2 => by simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hunionAB : A ∪ B = ctrl := by
    ext s; simp only [A, B, Finset.mem_union, Finset.mem_filter]; simp only [schedC5]; split_ifs <;> tauto
  have hB_win := count_mod_window (i + 1) (r - 1) 4 3 (by omega) (by omega)
  have hB_card : B.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 4 = 3)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs; simp only [B, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, schedC5] at hs ⊢
      refine ⟨by omega, ?_⟩; have h3 : (i + s.1) % 4 = 3 := by split_ifs at hs with h; exact h; omega
      rw [show i + 1 + (s.1 - 1) = i + s.1 by omega]; exact h3
    · intro s1 hs1 s2 hs2 heq; simp only [B, ctrl, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; exact Fin.ext (by omega)
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨⟨t + 1, by omega⟩, ?_, by omega⟩
      simp only [B, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, schedC5]
      rw [show i + (t + 1) = i + 1 + t by omega, ht.2]; simp
  have hctrl_card : ctrl.card = r - 1 := by
    have h1 : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
    have hc := congrArg Finset.card h1
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_not_mem (by simp [ctrl, s0])] at hc; omega
  have hAB_sum : A.card + B.card = r - 1 := by rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, hctrl_card]
  let c := minDist 5 (pin s0) (qout s0)
  have hc : c = 1 ∨ c = 2 := by have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin s0) (qout s0) (hpq s0); simp only [c, minDist]; omega
  obtain ⟨x, hx, y, hy, z, hz, e, he, heq_pow⟩ :=
    c5_schedule_1112_dyadic_all_r A.card B.card c hc ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
  obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
  let Cz : Finset (Fin r) := if z = 1 then {s0} else ∅
  let S := Ax ∪ By ∪ Cz
  apply hno; refine ⟨e, he, ?_⟩
  convert lift_from_subset_choices G r hr_ge2 cyc hcyc_inj pin qout hpq hmatch S using 1
  have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
  have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
  rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunionAB, Finset.sum_union hdisjAB]
  have hs0_term : (if s0 ∈ S then 5 - minDist 5 (pin s0) (qout s0) + 1 else minDist 5 (pin s0) (qout s0) + 1) =
      (c + 1) + (5 - 2 * c) * z := by
    have hnotA : s0 ∉ Ax := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_left _ (hAx_sub h))
    have hnotB : s0 ∉ By := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_right _ (hBy_sub h))
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> simp [S, Cz, hnotA, hnotB, c] <;> omega
  have hA_term : ∑ s ∈ A, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
      2 * A.card + 3 * x := by
    have h1 : ∑ s ∈ A, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
        ∑ s ∈ A, (2 + if s ∈ Ax then 3 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 5 (pin s) (qout s) = 1 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotB : s ∉ By := fun h => Finset.disjoint_left.mp hdisjAB hs (hBy_sub h)
      have hnotC : s ∉ Cz := fun h => by simp only [Cz] at h; split_ifs at h; simp [s0, Fin.ext_iff] at h; omega; simp at h
      by_cases htx : s ∈ Ax <;> simp [S, htx, hnotB, hnotC, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAx_sub, Finset.sum_const, smul_eq_mul, hAx_card]; ring
  have hB_term : ∑ s ∈ B, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
      3 * B.card + y := by
    have h1 : ∑ s ∈ B, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
        ∑ s ∈ B, (3 + if s ∈ By then 1 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 5 (pin s) (qout s) = 2 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotA : s ∉ Ax := fun h => Finset.disjoint_left.mp hdisjAB (hAx_sub h) hs
      have hnotC : s ∉ Cz := fun h => by simp only [Cz] at h; split_ifs at h; simp [s0, Fin.ext_iff] at h; omega; simp at h
      by_cases hty : s ∈ By <;> simp [S, hty, hnotA, hnotC, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBy_sub, Finset.sum_const, smul_eq_mul, hBy_card]; ring
  rw [hs0_term, hA_term, hB_term]; omega

/-! ### Section 5: THEOREM 2 — Unconditional Closure of ALL Bipartite Cubic `C_6`-Factor Graphs -/

lemma bipartite_same_cycle_color {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (hk_even : Even k)
    (col : ι × Fin k → Bool) (hcol : ∀ u v, G.toSimpleGraph.Adj u v → col u ≠ col v)
    (c : ι) (p q : Fin k) :
    col (c, p) = col (c, q) ↔ Even (minDist k p q) := by
  have hk0 : 0 < k := by have := G.hk; omega
  have hstep : ∀ j : ℕ, col (c, addPort k hk0 p j) = if Even j then col (c, p) else !(col (c, p)) := by
    intro j; induction j with
    | zero => simp [addPort, Nat.mod_eq_of_lt p.isLt]
    | succ j ih =>
      have hne := hcol _ _ (by simpa [arcVertex] using arcVertex_adj_step G c p false j)
      rw [ih] at hne
      by_cases hj : Even j
      · have hodd : ¬ Even (j + 1) := by rcases hj with ⟨m, rfl⟩; intro ⟨m', hm'⟩; omega
        simp only [hj, ↓reduceIte] at hne; simp only [hodd, ↓reduceIte]
        cases h0 : col (c, p) <;> cases h1 : col (c, addPort k hk0 p (j + 1)) <;> simp_all
      · have hev : Even (j + 1) := by
          rcases Nat.even_or_odd j with h | ⟨m, rfl⟩; exact absurd h hj; exact ⟨m + 1, by omega⟩
        simp only [hj, ↓reduceIte] at hne; simp only [hev, ↓reduceIte]
        cases h0 : col (c, p) <;> cases h1 : col (c, addPort k hk0 p (j + 1)) <;> simp_all
  have hq_eq : addPort k hk0 p (cwDist k p q) = q := by
    by_cases hpq : p = q
    · subst hpq; simp [cwDist, addPort, Nat.mod_eq_of_lt p.isLt]
    · simpa [arcVertex] using arcVertex_end k hk0 p q hpq false
  have hpar_min : Even (minDist k p q) ↔ Even (cwDist k p q) := by
    rcases hk_even with ⟨m, rfl⟩; simp only [minDist]
    by_cases h : cwDist (m + m) p q ≤ m + m - cwDist (m + m) p q
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega)]
      have hlt : cwDist (m + m) p q < m + m := by simp only [cwDist]; exact Nat.mod_lt _ (by omega)
      constructor <;> (intro ⟨a, ha⟩; exact ⟨m - a, by omega⟩)
  rw [hpar_min, ← hq_eq, hstep (cwDist k p q)]
  by_cases h : Even (cwDist k p q)
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]; cases col (c, p) <;> decide

/-- Theorem 15: Any chord inside a `C_6` of a bipartite `FactorGraph ι 6` yields a `C_4`. -/
theorem bip_c6_no_chord {ι : Type*} (G : FactorGraph ι 6) (hbip : IsBipartite G.toSimpleGraph)
    (c : ι) (p : Fin 6) (hchord : (G.M (c, p)).1 = c) : HasSimpleCycle G.toSimpleGraph 4 := by
  have hshort := chord_gives_short_cycle G c p hchord
  have heven := bipartite_cycle_even G.toSimpleGraph hbip _ hshort
  have hge3 := hshort.1
  have hd_le : minDist 6 p (G.M (c, p)).2 ≤ 3 := by simp only [minDist]; omega
  rcases heven with ⟨m, hm⟩
  rwa [show minDist 6 p (G.M (c, p)).2 + 1 = 4 by omega] at hshort

/-- Theorem 16: Distance-2 parallel edge between two `C_6`'s in a bipartite graph forces `C_8`. -/
theorem bip_c6_dist2_parallel_c8 {ι : Type*} (G : FactorGraph ι 6)
    (hbip : IsBipartite G.toSimpleGraph) (c1 c2 : ι) (hne : c1 ≠ c2)
    (p1 q1 : Fin 6) (hd1 : minDist 6 p1 q1 = 2)
    (hm1 : (G.M (c1, q1)).1 = c2) (hm2 : (G.M (c1, p1)).1 = c2) :
    HasSimpleCycle G.toSimpleGraph 8 := by
  rcases hbip with ⟨col, hcol⟩
  let p2 := (G.M (c1, q1)).2; let q2 := (G.M (c1, p1)).2
  have hpq1 : p1 ≠ q1 := fun h => by subst h; simp [minDist, cwDist] at hd1
  have hM1 : G.M (c1, q1) = (c2, p2) := Prod.ext hm1 rfl
  have hMp1 : G.M (c1, p1) = (c2, q2) := Prod.ext hm2 rfl
  have hM2 : G.M (c2, q2) = (c1, p1) := by rw [← hMp1, G.M_invol]
  have hpq2 : p2 ≠ q2 := fun heq => by
    have h1 : G.M (c1, q1) = G.M (c1, p1) := by rw [hM1, hMp1, heq]
    have h2 : (c1, q1) = (c1, p1) := by simpa [G.M_invol] using congrArg G.M h1
    exact hpq1 (congrArg Prod.snd h2).symm
  have hcol1 := (bipartite_same_cycle_color G ⟨3, rfl⟩ col hcol c1 p1 q1).mpr ⟨1, by omega⟩
  have hne_m1 := hcol _ _ (Or.inr hM1); have hne_m2 := hcol _ _ (Or.inr hM2)
  have hcol2 : col (c2, p2) = col (c2, q2) := by
    cases h0 : col (c1, p1) <;> cases h1 : col (c2, p2) <;> cases h2 : col (c2, q2) <;> simp_all
  have heven2 := (bipartite_same_cycle_color G ⟨3, rfl⟩ col hcol c2 p2 q2).mp hcol2
  have hd2 : minDist 6 p2 q2 = 2 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt p2 q2 hpq2; rcases heven2 with ⟨m, hm⟩; simp only [minDist] at hm ⊢; omega
  let cyc : Fin 2 → ι := ![c1, c2]
  have hcyc : Function.Injective cyc := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [cyc]
  let pin : Fin 2 → Fin 6 := ![p1, p2]; let qout : Fin 2 → Fin 6 := ![q1, q2]
  have hpq : ∀ t, pin t ≠ qout t := fun t => by fin_cases t <;> assumption
  have hmatch : ∀ t : Fin 2, G.M (cyc t, qout t) =
      (cyc ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩, pin ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩) :=
    fun t => by fin_cases t <;> simpa [cyc, pin, qout]
  convert lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch {1} using 1
  simp [Fin.sum_univ_two, pin, qout, hd1, hd2]

def schedC6 (t : ℕ) : ℕ := if t % 2 = 0 then 1 else 2

/-- Theorem 17: `[1, 2]` lift spectrum on bipartite `C_6` hits a power of 2 for all `r ≥ 3`. -/
theorem bip_c6_schedule_12_dyadic_all_r (a b c : ℕ)
    (hc : c = 1 ∨ c = 2 ∨ c = 3)
    (hbal : a ≤ b + 1 ∧ b ≤ a + 1)
    (hr_ge3 : 2 ≤ a + b)
    (heven : Even (2 * a + 3 * b + (c + 1))) :
    ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * a + 3 * b + (c + 1) + 4 * x + 2 * y + (6 - 2 * c) * z = 2 ^ e := by
  have hb1 : 1 ≤ b := by omega
  let Lmin := 2 * a + 3 * b + (c + 1); let Lmax := 6 * a + 5 * b + (7 - c)
  have hsolve : ∀ e, 2 ≤ e → Lmin ≤ 2 ^ e → 2 ^ e ≤ Lmax →
      ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧ Lmin + 4 * x + 2 * y + (6 - 2 * c) * z = 2 ^ e' := by
    intro e he h1 h2
    have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
      have : 2 ^ e = 2 ^ (e - 1) * 2 := by conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      omega⟩
    by_cases hle : 2 ^ e - Lmin ≤ 4 * a + 2 * b
    · have hev_diff : Even (2 ^ e - Lmin) := by rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := frob_4_2 a b (2 ^ e - Lmin) hb1 hev_diff hle
      exact ⟨x, hx, y, hy, 0, by omega, e, he, by omega⟩
    · have hev_diff : Even (2 ^ e - Lmin - (6 - 2 * c)) := by
        rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (3 - c), by omega⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := frob_4_2 a b (2 ^ e - Lmin - (6 - 2 * c)) hb1 hev_diff (by omega)
      exact ⟨x, hx, y, hy, 1, le_rfl, e, he, by omega⟩
  by_cases hb6 : 6 ≤ b
  · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) (by omega)
    exact hsolve e he h1 h2
  · rcases heven with ⟨m, hm⟩
    have hhit : (Lmin ≤ 8 ∧ 8 ≤ Lmax) ∨ (Lmin ≤ 16 ∧ 16 ≤ Lmax) ∨
                (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by omega
    rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsolve 3 (by omega) h1 h2
    · exact hsolve 4 (by omega) h1 h2
    · exact hsolve 5 (by omega) h1 h2
    · exact hsolve 6 (by omega) h1 h2

/-- MAIN THEOREM 18: Unconditional Closure of ALL Bipartite Cubic `C_6`-Factor Graphs (Unbounded `n`). -/
theorem erdos_gyarfas_bip_c6_factor {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : FactorGraph ι 6) (hbip : IsBipartite G.toSimpleGraph) :
    HasDyadicCycle G.toSimpleGraph := by
  classical
  by_contra hno
  have hno_chord : ∀ c p, (G.M (c, p)).1 ≠ c := fun c p hc => hno ⟨2, le_rfl, bip_c6_no_chord G hbip c p hc⟩
  let c0 : ι := Classical.arbitrary ι; let p0 : Fin 6 := ⟨0, by omega⟩
  let chooseQ : (ℕ → ι × Fin 6) → ℕ → Fin 6 := fun hist t =>
    let cur := hist t; let o := schedC6 t
    let qp := addPort 6 (by omega) cur.2 o; let qm := subPort 6 (by omega) cur.2 o
    if 1 ≤ t ∧ (G.M (cur.1, qp)).1 = (hist (t - 1)).1 then qm else qp
  let stepW : (ℕ → ι × Fin 6) → ℕ → ι × Fin 6 := fun hist t =>
    G.M ((hist t).1, chooseQ hist t)
  let walk : ℕ → ι × Fin 6 := evalWalk (c0, p0) stepW
  let walkQ : ℕ → Fin 6 := fun t => chooseQ walk t
  have hwalk_succ : ∀ t, walk (t + 1) = G.M ((walk t).1, walkQ t) := fun t =>
    evalWalk_succ (c0, p0) stepW t fun f g hfg => by
      simp only [stepW, chooseQ, hfg t le_rfl]
      by_cases ht1 : 1 ≤ t
      · rw [hfg (t - 1) (by omega)]
      · simp [ht1]
  have hwalk_dist : ∀ t, minDist 6 (walk t).2 (walkQ t) = schedC6 t := by
    intro t
    have ho : schedC6 t = 1 ∨ schedC6 t = 2 := by simp only [schedC6]; split_ifs <;> omega
    have hqp : minDist 6 (walk t).2 (addPort 6 (by omega) (walk t).2 (schedC6 t)) = schedC6 t := by
      have hp := (walk t).2.isLt; rcases ho with h | h <;> simp [minDist, cwDist, addPort, h] <;> omega
    have hqm : minDist 6 (walk t).2 (subPort 6 (by omega) (walk t).2 (schedC6 t)) = schedC6 t := by
      have hp := (walk t).2.isLt; rcases ho with h | h <;> simp [minDist, cwDist, subPort, h] <;> omega
    simp only [walkQ, chooseQ]; split_ifs <;> assumption
  have hwalk_pq : ∀ t, (walk t).2 ≠ walkQ t := fun t heq => by
    have hd := hwalk_dist t; rw [heq] at hd
    have h0 : minDist 6 (walkQ t) (walkQ t) = 0 := by simp [minDist, cwDist]
    have ho : schedC6 t = 1 ∨ schedC6 t = 2 := by simp only [schedC6]; split_ifs <;> omega
    omega
  obtain ⟨i, j, hij, hfeq, hdist⟩ := first_return_minimal (fun t => (walk t).1)
  let r := j - i
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt; have hr1 : j = i + 1 := by omega
    have hstep := hwalk_succ i; rw [← hr1] at hstep
    exact hno_chord (walk i).1 (walkQ i) (by rw [← hstep]; exact hfeq.symm)
  have hr_ge3 : 3 ≤ r := by
    by_contra hlt; have hr2 : r = 2 := by omega
    let t := j - 1
    have ht_eq : j = t + 1 := by omega
    have hi_eq : i = t - 1 := by omega
    have ht1 : 1 ≤ t := by omega
    have hstep := hwalk_succ t; rw [← ht_eq] at hstep
    let qp := addPort 6 (by omega) (walk t).2 (schedC6 t)
    let qm := subPort 6 (by omega) (walk t).2 (schedC6 t)
    have hcond : 1 ≤ t ∧ (G.M ((walk t).1, qp)).1 = (walk (t - 1)).1 := by
      by_contra hnc
      have hqeq : walkQ t = qp := if_neg hnc
      apply hnc
      refine ⟨ht1, ?_⟩
      rw [← hqeq, ← hstep, ← hi_eq]; exact hfeq.symm
    have hqeq : walkQ t = qm := if_pos hcond
    have hcm : (G.M ((walk t).1, qm)).1 = (walk (t - 1)).1 := by rw [← hqeq, ← hstep, ← hi_eq]; exact hfeq.symm
    have hd_pm : minDist 6 qp qm = 2 := by
      have hp := (walk t).2.isLt
      have ho : schedC6 t = 1 ∨ schedC6 t = 2 := by simp only [schedC6]; split_ifs <;> omega
      rcases ho with h | h <;> simp [qp, qm, addPort, subPort, minDist, cwDist, h] <;> omega
    have hcne : (walk t).1 ≠ (walk (t - 1)).1 := fun h => hno_chord (walk t).1 qp (by rw [hcond.2, h])
    exact hno ⟨3, by omega, bip_c6_dist2_parallel_c8 G hbip (walk t).1 (walk (t - 1)).1 hcne qp qm hd_pm hcm hcond.2⟩
  let cyc : Fin r → ι := fun s => (walk (i + s.1)).1
  have hcyc_inj : Function.Injective cyc := fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hdist (i + a.1) (i + b.1) (by omega) (by omega) hab
    · exact hdist (i + b.1) (i + a.1) (by omega) (by omega) hab.symm
  let pin : Fin r → Fin 6 := fun s => if s.1 = 0 then (walk j).2 else (walk (i + s.1)).2
  let qout : Fin r → Fin 6 := fun s => walkQ (i + s.1)
  have hpq : ∀ s : Fin r, pin s ≠ qout s := by
    intro s; by_cases hs : s.1 = 0
    · simp only [pin, qout, hs, ↓reduceIte, Nat.add_zero]; intro heq
      have h1 : walk (i + 1) = ((walk (j - 1)).1, walkQ (j - 1)) := by
        have h := hwalk_succ (j - 1); rw [show j - 1 + 1 = j by omega] at h
        have hmj : G.M (walk j) = ((walk (j - 1)).1, walkQ (j - 1)) := by rw [h, G.M_invol]
        rw [show walk j = ((walk i).1, walkQ i) from Prod.ext hfeq.symm heq, ← hwalk_succ i] at hmj
        exact hmj
      exact hdist (i + 1) (j - 1) (by omega) (by omega) (congrArg Prod.fst h1)
    · simp only [pin, qout, hs, ↓reduceIte]; exact hwalk_pq (i + s.1)
  have hmatch : ∀ s : Fin r, G.M (cyc s, qout s) =
      (cyc ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩, pin ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro s; by_cases hs : s.1 + 1 < r
    · simp only [cyc, pin, qout, Nat.mod_eq_of_lt hs, show s.1 + 1 ≠ 0 by omega, ↓reduceIte]
      have h := hwalk_succ (i + s.1); rw [show i + s.1 + 1 = i + (s.1 + 1) by omega] at h; exact h.symm
    · have hmod : (s.1 + 1) % r = 0 := by rw [show s.1 + 1 = r by omega, Nat.mod_self]
      simp only [cyc, pin, qout, hmod, ↓reduceIte, Nat.add_zero]
      have h := hwalk_succ (i + s.1); rw [show i + s.1 + 1 = j by omega] at h; rw [← h]; exact Prod.ext hfeq.symm rfl
  let s0 : Fin r := ⟨0, by omega⟩
  let ctrl := Finset.univ.filter (fun s : Fin r => s.1 ≠ 0)
  let A := ctrl.filter (fun s : Fin r => schedC6 (i + s.1) = 1)
  let B := ctrl.filter (fun s : Fin r => schedC6 (i + s.1) = 2)
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun s h1 h2 => by simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hunionAB : A ∪ B = ctrl := by
    ext s; simp only [A, B, Finset.mem_union, Finset.mem_filter]; simp only [schedC6]; split_ifs <;> tauto
  have hA_win := count_mod_window (i + 1) (r - 1) 2 0 (by omega) (by omega)
  have hA_card : A.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 2 = 0)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs; simp only [A, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, schedC6] at hs ⊢
      refine ⟨by omega, ?_⟩; have h0 : (i + s.1) % 2 = 0 := by split_ifs at hs with h; exact h; omega
      rw [show i + 1 + (s.1 - 1) = i + s.1 by omega]; exact h0
    · intro s1 hs1 s2 hs2 heq; simp only [A, ctrl, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; exact Fin.ext (by omega)
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨⟨t + 1, by omega⟩, ?_, by omega⟩
      simp only [A, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, schedC6]
      rw [show i + (t + 1) = i + 1 + t by omega, ht.2]; simp
  have hctrl_card : ctrl.card = r - 1 := by
    have h1 : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
    have hc := congrArg Finset.card h1
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_not_mem (by simp [ctrl, s0])] at hc; omega
  have hAB_sum : A.card + B.card = r - 1 := by rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, hctrl_card]
  let c := minDist 6 (pin s0) (qout s0)
  have hc : c = 1 ∨ c = 2 ∨ c = 3 := by have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin s0) (qout s0) (hpq s0); simp only [c, minDist]; omega
  have hall_short : HasSimpleCycle G.toSimpleGraph (2 * A.card + 3 * B.card + (c + 1)) := by
    convert lift_from_subset_choices G r (by omega) cyc hcyc_inj pin qout hpq hmatch ∅ using 1
    have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
    rw [huniv_eq, Finset.sum_insert (by simp [ctrl, s0]), ← hunionAB, Finset.sum_union hdisjAB]
    have hA0 : ∑ s ∈ A, (if s ∈ (∅ : Finset (Fin r)) then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) = 2 * A.card := by
      have : ∑ s ∈ A, (minDist 6 (pin s) (qout s) + 1) = ∑ _s ∈ A, 2 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have hB0 : ∑ s ∈ B, (if s ∈ (∅ : Finset (Fin r)) then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) = 3 * B.card := by
      have : ∑ s ∈ B, (minDist 6 (pin s) (qout s) + 1) = ∑ _s ∈ B, 3 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    rw [hA0, hB0]; simp [c]; ring
  have heven_min := bipartite_cycle_even G.toSimpleGraph hbip _ hall_short
  obtain ⟨x, hx, y, hy, z, hz, e, he, heq_pow⟩ :=
    bip_c6_schedule_12_dyadic_all_r A.card B.card c hc ⟨by omega, by omega⟩ (by omega) heven_min
  obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
  let Cz : Finset (Fin r) := if z = 1 then {s0} else ∅
  let S := Ax ∪ By ∪ Cz
  apply hno; refine ⟨e, he, ?_⟩
  convert lift_from_subset_choices G r (by omega) cyc hcyc_inj pin qout hpq hmatch S using 1
  have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
  have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
  rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunionAB, Finset.sum_union hdisjAB]
  have hs0_term : (if s0 ∈ S then 6 - minDist 6 (pin s0) (qout s0) + 1 else minDist 6 (pin s0) (qout s0) + 1) =
      (c + 1) + (6 - 2 * c) * z := by
    have hnotA : s0 ∉ Ax := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_left _ (hAx_sub h))
    have hnotB : s0 ∉ By := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_right _ (hBy_sub h))
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> simp [S, Cz, hnotA, hnotB, c] <;> omega
  have hA_term : ∑ s ∈ A, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
      2 * A.card + 4 * x := by
    have h1 : ∑ s ∈ A, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
        ∑ s ∈ A, (2 + if s ∈ Ax then 4 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 6 (pin s) (qout s) = 1 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotB : s ∉ By := fun h => Finset.disjoint_left.mp hdisjAB hs (hBy_sub h)
      have hnotC : s ∉ Cz := fun h => by simp only [Cz] at h; split_ifs at h; simp [s0, Fin.ext_iff] at h; omega; simp at h
      by_cases htx : s ∈ Ax <;> simp [S, htx, hnotB, hnotC, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAx_sub, Finset.sum_const, smul_eq_mul, hAx_card]; ring
  have hB_term : ∑ s ∈ B, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
      3 * B.card + 2 * y := by
    have h1 : ∑ s ∈ B, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
        ∑ s ∈ B, (3 + if s ∈ By then 2 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 6 (pin s) (qout s) = 2 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotA : s ∉ Ax := fun h => Finset.disjoint_left.mp hdisjAB (hAx_sub h) hs
      have hnotC : s ∉ Cz := fun h => by simp only [Cz] at h; split_ifs at h; simp [s0, Fin.ext_iff] at h; omega; simp at h
      by_cases hty : s ∈ By <;> simp [S, hty, hnotA, hnotC, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBy_sub, Finset.sum_const, smul_eq_mul, hBy_card]; ring
  rw [hs0_term, hA_term, hB_term]; omega

/-! ### Section 6: Exact Arithmetic Spectra for Bipartite Girth-10, Girth-12, and Girth-14 -/

/-- Theorem 19: Bipartite Girth-10 `C_10`-factor `[1, 2, 3]` lift spectrum hits a power of 2. -/
theorem bip_c10_schedule_123_dyadic_all_r (n1 n2 n3 c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ 5)
    (hbal : n1 ≤ n2 + 1 ∧ n2 ≤ n1 + 1 ∧ n2 ≤ n3 + 1 ∧ n3 ≤ n2 + 1 ∧ n1 ≤ n3 + 1 ∧ n3 ≤ n1 + 1)
    (hr_ge2 : 1 ≤ n1 + n2 + n3)
    (heven : Even (2 * n1 + 3 * n2 + 4 * n3 + (c + 1)))
    (hgirth10 : 10 ≤ 2 * n1 + 3 * n2 + 4 * n3 + (c + 1))
    (hnot_bad1 : ¬ (n1 = 0 ∧ n2 = 0 ∧ n3 = 1 ∧ c = 5))
    (hnot_bad2 : ¬ (n1 = 1 ∧ n2 = 0 ∧ n3 = 1 ∧ c = 3)) :
    ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * n1 + 3 * n2 + 4 * n3 + (c + 1) + 8 * x + 6 * y + 4 * z + (10 - 2 * c) * w = 2 ^ e := by
  let Lmin := 2 * n1 + 3 * n2 + 4 * n3 + (c + 1)
  let Lmax := 10 * n1 + 9 * n2 + 8 * n3 + (11 - c)
  by_cases hge2 : 2 ≤ n1 ∧ 2 ≤ n2 ∧ 2 ≤ n3
  · rcases hge2 with ⟨hn1, hn2, hn3⟩
    have hsolve : ∀ e, 2 ≤ e → Lmin + 4 ≤ 2 ^ e → 2 ^ e + 4 ≤ Lmax →
        ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧
          Lmin + 8 * x + 6 * y + 4 * z + (10 - 2 * c) * w = 2 ^ e' := by
      intro e he h1 h2
      have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
        have : 2 ^ e = 2 ^ (e - 1) * 2 := by conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        omega⟩
      by_cases hle : (2 ^ e - Lmin) + 4 ≤ 8 * n1 + 6 * n2 + 4 * n3
      · have hev_diff : Even (2 ^ e - Lmin) := by rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := frob_8_6_4 n1 n2 n3 (2 ^ e - Lmin) hn1 hn2 hn3 hev_diff (by omega) hle
        exact ⟨x, hx, y, hy, z, hz, 0, by omega, e, he, by omega⟩
      · have hev_diff : Even (2 ^ e - Lmin - (10 - 2 * c)) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (5 - c), by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ :=
          frob_8_6_4 n1 n2 n3 (2 ^ e - Lmin - (10 - 2 * c)) hn1 hn2 hn3 hev_diff (by omega) (by omega)
        exact ⟨x, hx, y, hy, z, hz, 1, le_rfl, e, he, by omega⟩
    by_cases hbig : 2 * (Lmin + 4) ≤ Lmax - 4
    · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval (Lmin + 4) (Lmax - 4) (by omega) hbig
      exact hsolve e he h1 (by omega)
    · exact hsolve 5 (by omega) (by omega) (by omega)
  · rcases heven with ⟨m, hm⟩
    have hn1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 := by omega
    have hn2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 2 := by omega
    have hn3 : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 := by omega
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases hn1 with rfl | rfl | rfl <;> rcases hn2 with rfl | rfl | rfl <;>
    rcases hn3 with rfl | rfl | rfl <;> rcases hc_cases with rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals first
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 2, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 2, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 2, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 2, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 2, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 2, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 2, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 2, by omega, 2, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 2, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 2, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 2, by omega, 0, by omega, 5, by omega, by omega⟩

/-- Theorem 20: Bipartite Girth-12 `C_12`-factor `[1, 3, 5]` lift spectrum hits a power of 2. -/
theorem bip_c12_schedule_135_dyadic_all_r (n1 n2 n3 c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ 6)
    (hbal : n1 ≤ n2 + 1 ∧ n2 ≤ n1 + 1 ∧ n2 ≤ n3 + 1 ∧ n3 ≤ n2 + 1 ∧ n1 ≤ n3 + 1 ∧ n3 ≤ n1 + 1)
    (hr_ge2 : 1 ≤ n1 + n2 + n3)
    (heven : Even (2 * n1 + 4 * n2 + 6 * n3 + (c + 1)))
    (hgirth12 : 12 ≤ 2 * n1 + 4 * n2 + 6 * n3 + (c + 1))
    (hnot_bad1 : ¬ (n1 = 1 ∧ n2 = 0 ∧ n3 = 1 ∧ c = 3))
    (hnot_bad2 : ¬ (n1 = 1 ∧ n2 = 1 ∧ n3 = 0 ∧ c = 5))
    (hnot_bad3 : ¬ (n1 = 0 ∧ n2 = 1 ∧ n3 = 1 ∧ c = 1)) :
    ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * n1 + 4 * n2 + 6 * n3 + (c + 1) + 10 * x + 6 * y + 2 * z + (12 - 2 * c) * w = 2 ^ e := by
  let Lmin := 2 * n1 + 4 * n2 + 6 * n3 + (c + 1)
  let Lmax := 12 * n1 + 10 * n2 + 8 * n3 + (13 - c)
  by_cases hge : 1 ≤ n2 ∧ 2 ≤ n3
  · rcases hge with ⟨hn2, hn3⟩
    have hsolve : ∀ e, 2 ≤ e → Lmin ≤ 2 ^ e → 2 ^ e ≤ Lmax →
        ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧
          Lmin + 10 * x + 6 * y + 2 * z + (12 - 2 * c) * w = 2 ^ e' := by
      intro e he h1 h2
      have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
        have : 2 ^ e = 2 ^ (e - 1) * 2 := by conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        omega⟩
      by_cases hle : 2 ^ e - Lmin ≤ 10 * n1 + 6 * n2 + 2 * n3
      · have hev_diff : Even (2 ^ e - Lmin) := by rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := frob_10_6_2 n1 n2 n3 (2 ^ e - Lmin) hn2 hn3 hev_diff hle
        exact ⟨x, hx, y, hy, z, hz, 0, by omega, e, he, by omega⟩
      · have hev_diff : Even (2 ^ e - Lmin - (12 - 2 * c)) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (6 - c), by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ :=
          frob_10_6_2 n1 n2 n3 (2 ^ e - Lmin - (12 - 2 * c)) hn2 hn3 hev_diff (by omega)
        exact ⟨x, hx, y, hy, z, hz, 1, le_rfl, e, he, by omega⟩
    by_cases hbig : 2 * Lmin ≤ Lmax
    · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) hbig
      exact hsolve e he h1 h2
    · have hhit : (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by omega
      rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsolve 5 (by omega) h1 h2
      · exact hsolve 6 (by omega) h1 h2
  · rcases heven with ⟨m, hm⟩
    have hn1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 := by omega
    have hn2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 2 := by omega
    have hn3 : n3 = 0 ∨ n3 = 1 := by omega
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases hn1 with rfl | rfl | rfl <;> rcases hn2 with rfl | rfl | rfl <;>
    rcases hn3 with rfl | rfl <;> rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals first
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 2, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 2, by omega, 1, by omega, 1, by omega, 6, by omega, by omega⟩

/-- Theorem 21: Bipartite Girth-14 `C_14`-factor `[1, 4, 1, 6]` lift spectrum hits a power of 2. -/
theorem bip_c14_schedule_1416_dyadic_all_r (n1 n4 n6 c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ 7)
    (hbal : n4 ≤ n6 + 1 ∧ n6 ≤ n4 + 1 ∧ 2 * n4 ≤ n1 + 2 ∧ n1 ≤ 2 * n4 + 2 ∧
            2 * n6 ≤ n1 + 2 ∧ n1 ≤ 2 * n6 + 2)
    (hr_ge2 : 1 ≤ n1 + n4 + n6)
    (heven : Even (2 * n1 + 5 * n4 + 7 * n6 + (c + 1)))
    (hgirth14 : 14 ≤ 2 * n1 + 5 * n4 + 7 * n6 + (c + 1))
    (hnot_bad : ¬ (n1 = 1 ∧ n4 = 1 ∧ n6 = 1 ∧ c = 7)) :
    ∃ x ≤ n1, ∃ y ≤ n4, ∃ z ≤ n6, ∃ w ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * n1 + 5 * n4 + 7 * n6 + (c + 1) + 12 * x + 6 * y + 2 * z + (14 - 2 * c) * w = 2 ^ e := by
  let Lmin := 2 * n1 + 5 * n4 + 7 * n6 + (c + 1)
  let Lmax := 14 * n1 + 11 * n4 + 9 * n6 + (15 - c)
  by_cases hge : 1 ≤ n4 ∧ 2 ≤ n6
  · rcases hge with ⟨hn4, hn6⟩
    have hsolve : ∀ e, 2 ≤ e → Lmin ≤ 2 ^ e → 2 ^ e ≤ Lmax →
        ∃ x ≤ n1, ∃ y ≤ n4, ∃ z ≤ n6, ∃ w ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧
          Lmin + 12 * x + 6 * y + 2 * z + (14 - 2 * c) * w = 2 ^ e' := by
      intro e he h1 h2
      have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
        have : 2 ^ e = 2 ^ (e - 1) * 2 := by conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        omega⟩
      by_cases hle : 2 ^ e - Lmin ≤ 12 * n1 + 6 * n4 + 2 * n6
      · have hev_diff : Even (2 ^ e - Lmin) := by rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := frob_12_6_2 n1 n4 n6 (2 ^ e - Lmin) hn4 hn6 hev_diff hle
        exact ⟨x, hx, y, hy, z, hz, 0, by omega, e, he, by omega⟩
      · have hev_diff : Even (2 ^ e - Lmin - (14 - 2 * c)) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (7 - c), by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ :=
          frob_12_6_2 n1 n4 n6 (2 ^ e - Lmin - (14 - 2 * c)) hn4 hn6 hev_diff (by omega)
        exact ⟨x, hx, y, hy, z, hz, 1, le_rfl, e, he, by omega⟩
    by_cases hbig : 2 * Lmin ≤ Lmax
    · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) hbig
      exact hsolve e he h1 h2
    · have hhit : (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by omega
      rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsolve 5 (by omega) h1 h2
      · exact hsolve 6 (by omega) h1 h2
  · rcases heven with ⟨m, hm⟩
    have hn4 : n4 = 0 ∨ n4 = 1 ∨ n4 = 2 := by omega
    have hn6 : n6 = 0 ∨ n6 = 1 := by omega
    have hn1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 ∨ n1 = 3 ∨ n1 = 4 := by omega
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases hn4 with rfl | rfl | rfl <;> rcases hn6 with rfl | rfl <;>
    rcases hn1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals first
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 2, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨2, by omega, 2, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨3, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨3, by omega, 0, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨3, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨3, by omega, 1, by omega, 1, by omega, 1, by omega, 6, by omega, by omega⟩
      | exact ⟨3, by omega, 2, by omega, 1, by omega, 0, by omega, 6, by omega, by omega⟩
      | exact ⟨3, by omega, 2, by omega, 1, by omega, 1, by omega, 6, by omega, by omega⟩
      | exact ⟨4, by omega, 1, by omega, 1, by omega, 0, by omega, 6, by omega, by omega⟩
      | exact ⟨4, by omega, 2, by omega, 1, by omega, 0, by omega, 6, by omega, by omega⟩
      | exact ⟨4, by omega, 2, by omega, 1, by omega, 1, by omega, 6, by omega, by omega⟩

/-! ### Section 7: MAIN THEOREM 22 — Unconditional Closure of ALL Bipartite Girth-14 `C_14`-Factor Graphs -/

def schedC14 (t : ℕ) : ℕ :=
  if t % 4 = 1 then 4 else if t % 4 = 3 then 6 else 1

/-- MAIN THEOREM 22: Unconditional Closure of ALL Bipartite Girth-14 `C_14`-Factor Graphs (Unbounded `n`). -/
theorem erdos_gyarfas_bip_c14_girth14 {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : FactorGraph ι 14) (hbip : IsBipartite G.toSimpleGraph)
    (hgirth : HasGirthAtLeast G.toSimpleGraph 14) :
    HasDyadicCycle G.toSimpleGraph := by
  classical
  by_contra hno
  have hno_chord : ∀ c p, (G.M (c, p)).1 ≠ c := girth_no_chord G (by omega) hgirth
  let c0 : ι := Classical.arbitrary ι; let p0 : Fin 14 := ⟨0, by omega⟩
  let initS : (ι × Fin 14) × Fin 14 := ((c0, p0), addPort 14 (by omega) p0 (schedC14 0))
  let chooseQ : (ℕ → (ι × Fin 14) × Fin 14) → ℕ → ι → Fin 14 → Fin 14 := fun hist t c p =>
    let o := schedC14 t; let qp := addPort 14 (by omega) p o; let qm := subPort 14 (by omega) p o
    if 3 ≤ t ∧ G.M (c, qp) = ((hist (t - 3)).1.1, addPort 14 (by omega) (hist (t - 3)).2 7)
    then qm else qp
  let stepS : (ℕ → (ι × Fin 14) × Fin 14) → ℕ → (ι × Fin 14) × Fin 14 := fun hist t =>
    let prev := hist t
    let cur := G.M (prev.1.1, prev.2)
    (cur, chooseQ hist (t + 1) cur.1 cur.2)
  let state : ℕ → (ι × Fin 14) × Fin 14 := evalWalk initS stepS
  let walk : ℕ → ι × Fin 14 := fun t => (state t).1
  let walkQ : ℕ → Fin 14 := fun t => (state t).2
  have hstate_succ : ∀ t, state (t + 1) = stepS state t := fun t =>
    evalWalk_succ initS stepS t fun f g hfg => by
      simp only [stepS, chooseQ, hfg t le_rfl]
      by_cases h3 : 3 ≤ t + 1
      · rw [hfg (t + 1 - 3) (by omega)]
      · simp [h3]
  have hwalk_succ : ∀ t, walk (t + 1) = G.M ((walk t).1, walkQ t) := fun t =>
    congrArg Prod.fst (hstate_succ t)
  have hwalkQ_succ : ∀ t,
      walkQ (t + 1) = chooseQ state (t + 1) (walk (t + 1)).1 (walk (t + 1)).2 := fun t => by
    have h1 := congrArg Prod.snd (hstate_succ t)
    simpa [walk, walkQ, stepS, hwalk_succ t] using h1
  have hwalk_dist : ∀ t, minDist 14 (walk t).2 (walkQ t) = schedC14 t := by
    intro t
    have ho : schedC14 t = 1 ∨ schedC14 t = 4 ∨ schedC14 t = 6 := by simp only [schedC14]; split_ifs <;> omega
    have hqp : minDist 14 (walk t).2 (addPort 14 (by omega) (walk t).2 (schedC14 t)) = schedC14 t := by
      have hp := (walk t).2.isLt; rcases ho with h | h | h <;> simp [minDist, cwDist, addPort, h] <;> omega
    have hqm : minDist 14 (walk t).2 (subPort 14 (by omega) (walk t).2 (schedC14 t)) = schedC14 t := by
      have hp := (walk t).2.isLt; rcases ho with h | h | h <;> simp [minDist, cwDist, subPort, h] <;> omega
    cases t with
    | zero => simpa [walk, walkQ, state, evalWalk_zero, initS] using hqp
    | succ t' => rw [hwalkQ_succ t']; simp only [chooseQ]; split_ifs <;> assumption
  have hwalk_pq : ∀ t, (walk t).2 ≠ walkQ t := fun t heq => by
    have hd := hwalk_dist t; rw [heq] at hd
    have h0 : minDist 14 (walkQ t) (walkQ t) = 0 := by simp [minDist, cwDist]
    have ho : schedC14 t = 1 ∨ schedC14 t = 4 ∨ schedC14 t = 6 := by simp only [schedC14]; split_ifs <;> omega
    omega
  obtain ⟨i, j, hij, hfeq, hdist⟩ := first_return_minimal (fun t => (walk t).1)
  let r := j - i
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt; have hr1 : j = i + 1 := by omega
    have hstep := hwalk_succ i; rw [← hr1] at hstep
    exact hno_chord (walk i).1 (walkQ i) (by rw [← hstep]; exact hfeq.symm)
  let cyc : Fin r → ι := fun s => (walk (i + s.1)).1
  have hcyc_inj : Function.Injective cyc := fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hdist (i + a.1) (i + b.1) (by omega) (by omega) hab
    · exact hdist (i + b.1) (i + a.1) (by omega) (by omega) hab.symm
  let pin : Fin r → Fin 14 := fun s => if s.1 = 0 then (walk j).2 else (walk (i + s.1)).2
  let qout : Fin r → Fin 14 := fun s => walkQ (i + s.1)
  have hpq : ∀ s : Fin r, pin s ≠ qout s := by
    intro s; by_cases hs : s.1 = 0
    · simp only [pin, qout, hs, ↓reduceIte, Nat.add_zero]; intro heq
      have h1 : walk (i + 1) = ((walk (j - 1)).1, walkQ (j - 1)) := by
        have h := hwalk_succ (j - 1); rw [show j - 1 + 1 = j by omega] at h
        have hmj : G.M (walk j) = ((walk (j - 1)).1, walkQ (j - 1)) := by rw [h, G.M_invol]
        rw [show walk j = ((walk i).1, walkQ i) from Prod.ext hfeq.symm heq, ← hwalk_succ i] at hmj
        exact hmj
      by_cases hlt : i + 1 < j - 1
      · exact hdist (i + 1) (j - 1) hlt (by omega) (congrArg Prod.fst h1)
      · rw [show j - 1 = i + 1 by omega] at h1; exact hwalk_pq (i + 1) (congrArg Prod.snd h1)
    · simp only [pin, qout, hs, ↓reduceIte]; exact hwalk_pq (i + s.1)
  have hmatch : ∀ s : Fin r, G.M (cyc s, qout s) =
      (cyc ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩, pin ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro s; by_cases hs : s.1 + 1 < r
    · simp only [cyc, pin, qout, Nat.mod_eq_of_lt hs, show s.1 + 1 ≠ 0 by omega, ↓reduceIte]
      have h := hwalk_succ (i + s.1); rw [show i + s.1 + 1 = i + (s.1 + 1) by omega] at h; exact h.symm
    · have hmod : (s.1 + 1) % r = 0 := by rw [show s.1 + 1 = r by omega, Nat.mod_self]
      simp only [cyc, pin, qout, hmod, ↓reduceIte, Nat.add_zero]
      have h := hwalk_succ (i + s.1); rw [show i + s.1 + 1 = j by omega] at h; rw [← h]; exact Prod.ext hfeq.symm rfl
  let s0 : Fin r := ⟨0, by omega⟩
  let c := minDist 14 (pin s0) (qout s0)
  have hnot_r4c7 : ¬ (r = 4 ∧ c = 7) := by
    rintro ⟨hr4, hc7⟩
    let t := j - 1; have ht_eq : j = t + 1 := by omega; have hi_eq : i = t - 3 := by omega; have ht3 : 3 ≤ t := by omega
    have hstep := hwalk_succ t; rw [← ht_eq] at hstep
    have hantip : (walk j).2 = addPort 14 (by omega) (walkQ i) 7 := by
      have hp := (walk j).2.isLt; have hq := (walkQ i).isLt
      have hc7' : minDist 14 (walk j).2 (walkQ i) = 7 := by simpa [c, pin, qout, s0] using hc7
      simp only [minDist, cwDist] at hc7'; apply Fin.ext; simp only [addPort]; omega
    have hMj : G.M ((walk t).1, walkQ t) = ((state (t - 3)).1.1, addPort 14 (by omega) (state (t - 3)).2 7) := by
      rw [← hstep, ← hi_eq]; exact Prod.ext hfeq.symm hantip
    have hqdef : walkQ t = chooseQ state t (walk t).1 (walk t).2 := by
      have ht_pos : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_pos]; simpa [← ht_pos] using hwalkQ_succ (t - 1)
    let qp := addPort 14 (by omega) (walk t).2 (schedC14 t)
    let qm := subPort 14 (by omega) (walk t).2 (schedC14 t)
    have hqp_ne_qm : qp ≠ qm := by
      intro heq; have hval := congrArg Fin.val heq; have hp := (walk t).2.isLt
      have ho : schedC14 t = 1 ∨ schedC14 t = 4 ∨ schedC14 t = 6 := by simp only [schedC14]; split_ifs <;> omega
      rcases ho with h | h | h <;> simp [qp, qm, addPort, subPort, h] at hval <;> omega
    have hcond : 3 ≤ t ∧ G.M ((walk t).1, qp) = ((state (t - 3)).1.1, addPort 14 (by omega) (state (t - 3)).2 7) := by
      by_contra hnc
      have hqeq : walkQ t = qp := by rw [hqdef]; exact if_neg hnc
      exact hnc ⟨ht3, by rw [← hqeq]; exact hMj⟩
    have hqeq : walkQ t = qm := by rw [hqdef]; exact if_pos hcond
    have hMeq : G.M ((walk t).1, qp) = G.M ((walk t).1, qm) := hcond.2.trans (by rw [← hqeq]; exact hMj.symm)
    have hpeq : ((walk t).1, qp) = ((walk t).1, qm) := by simpa [G.M_invol] using congrArg G.M hMeq
    exact hqp_ne_qm (congrArg Prod.snd hpeq)
  let ctrl := Finset.univ.filter (fun s : Fin r => s.1 ≠ 0)
  let N1 := ctrl.filter (fun s : Fin r => schedC14 (i + s.1) = 1)
  let N4 := ctrl.filter (fun s : Fin r => schedC14 (i + s.1) = 4)
  let N6 := ctrl.filter (fun s : Fin r => schedC14 (i + s.1) = 6)
  have hdisj14 : Disjoint N1 N4 := Finset.disjoint_left.mpr fun s h1 h2 => by simp only [N1, N4, Finset.mem_filter] at h1 h2; omega
  have hdisj16 : Disjoint N1 N6 := Finset.disjoint_left.mpr fun s h1 h2 => by simp only [N1, N6, Finset.mem_filter] at h1 h2; omega
  have hdisj46 : Disjoint N4 N6 := Finset.disjoint_left.mpr fun s h1 h2 => by simp only [N4, N6, Finset.mem_filter] at h1 h2; omega
  have hunion : N1 ∪ (N4 ∪ N6) = ctrl := by
    ext s; simp only [N1, N4, N6, Finset.mem_union, Finset.mem_filter]; simp only [schedC14]; split_ifs <;> tauto
  have hctrl_card : ctrl.card = r - 1 := by
    have h1 : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
    have hc := congrArg Finset.card h1
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_not_mem (by simp [ctrl, s0])] at hc; omega
  have hsum_card : N1.card + N4.card + N6.card = r - 1 := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj14, hdisj16⟩)
    rw [Finset.card_union_of_disjoint hdisj46, hunion, hctrl_card] at h1; omega
  have hN4_win := count_mod_window (i + 1) (r - 1) 4 1 (by omega) (by omega)
  have hN6_win := count_mod_window (i + 1) (r - 1) 4 3 (by omega) (by omega)
  have hN4_card : N4.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 4 = 1)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs; simp only [N4, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, schedC14] at hs ⊢
      refine ⟨by omega, ?_⟩; have h1 : (i + s.1) % 4 = 1 := by split_ifs at hs with h; exact h; all_goals omega
      rw [show i + 1 + (s.1 - 1) = i + s.1 by omega]; exact h1
    · intro s1 hs1 s2 hs2 heq; simp only [N4, ctrl, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; exact Fin.ext (by omega)
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨⟨t + 1, by omega⟩, ?_, by omega⟩
      simp only [N4, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, schedC14]
      rw [show i + (t + 1) = i + 1 + t by omega, ht.2]; simp
  have hN6_card : N6.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 4 = 3)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs; simp only [N6, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, schedC14] at hs ⊢
      refine ⟨by omega, ?_⟩; have h3 : (i + s.1) % 4 = 3 := by split_ifs at hs with h1 h2; omega; exact h2; omega
      rw [show i + 1 + (s.1 - 1) = i + s.1 by omega]; exact h3
    · intro s1 hs1 s2 hs2 heq; simp only [N6, ctrl, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; exact Fin.ext (by omega)
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨⟨t + 1, by omega⟩, ?_, by omega⟩
      simp only [N6, ctrl, Finset.mem_filter, Finset.mem_univ, true_and, schedC14]
      rw [show i + (t + 1) = i + 1 + t by omega, ht.2]; simp
  have hc_range : 1 ≤ c ∧ c ≤ 7 := by have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin s0) (qout s0) (hpq s0); simp only [c, minDist]; omega
  have hall_short : HasSimpleCycle G.toSimpleGraph (2 * N1.card + 5 * N4.card + 7 * N6.card + (c + 1)) := by
    convert lift_from_subset_choices G r hr_ge2 cyc hcyc_inj pin qout hpq hmatch ∅ using 1
    have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
    rw [huniv_eq, Finset.sum_insert (by simp [ctrl, s0]), ← hunion,
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj14, hdisj16⟩), Finset.sum_union hdisj46]
    have h1 : ∑ s ∈ N1, (if s ∈ (∅ : Finset (Fin r)) then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) = 2 * N1.card := by
      have : ∑ s ∈ N1, (minDist 14 (pin s) (qout s) + 1) = ∑ _s ∈ N1, 2 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h4 : ∑ s ∈ N4, (if s ∈ (∅ : Finset (Fin r)) then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) = 5 * N4.card := by
      have : ∑ s ∈ N4, (minDist 14 (pin s) (qout s) + 1) = ∑ _s ∈ N4, 5 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h6 : ∑ s ∈ N6, (if s ∈ (∅ : Finset (Fin r)) then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) = 7 * N6.card := by
      have : ∑ s ∈ N6, (minDist 14 (pin s) (qout s) + 1) = ∑ _s ∈ N6, 7 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    rw [h1, h4, h6]; simp [c]; ring
  have heven_min := bipartite_cycle_even G.toSimpleGraph hbip _ hall_short
  have hgirth_min := hgirth _ hall_short
  obtain ⟨x, hx, y, hy, z, hz, w, hw, e, he, heq_pow⟩ :=
    bip_c14_schedule_1416_dyadic_all_r N1.card N4.card N6.card c hc_range
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (by omega) heven_min hgirth_min (by intro ⟨a, b, d, e'⟩; exact hnot_r4c7 ⟨by omega, e'⟩)
  obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
  obtain ⟨Cz, hCz_sub, hCz_card⟩ := Finset.exists_subset_card_eq hz
  let Dw : Finset (Fin r) := if w = 1 then {s0} else ∅
  let S := Ax ∪ By ∪ Cz ∪ Dw
  apply hno; refine ⟨e, he, ?_⟩
  convert lift_from_subset_choices G r hr_ge2 cyc hcyc_inj pin qout hpq hmatch S using 1
  have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]; omega
  have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
  rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunion,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj14, hdisj16⟩), Finset.sum_union hdisj46]
  have hs0_term : (if s0 ∈ S then 14 - minDist 14 (pin s0) (qout s0) + 1 else minDist 14 (pin s0) (qout s0) + 1) =
      (c + 1) + (14 - 2 * c) * w := by
    have hnot1 : s0 ∉ Ax := fun h => hs0_not_ctrl (hunion ▸ Finset.mem_union_left _ (hAx_sub h))
    have hnot4 : s0 ∉ By := fun h => hs0_not_ctrl (hunion ▸ Finset.mem_union_right _ (Finset.mem_union_left _ (hBy_sub h)))
    have hnot6 : s0 ∉ Cz := fun h => hs0_not_ctrl (hunion ▸ Finset.mem_union_right _ (Finset.mem_union_right _ (hCz_sub h)))
    have hw01 : w = 0 ∨ w = 1 := by omega
    rcases hw01 with rfl | rfl <;> simp [S, Dw, hnot1, hnot4, hnot6, c] <;> omega
  have h1_term : ∑ s ∈ N1, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
      2 * N1.card + 12 * x := by
    have h1 : ∑ s ∈ N1, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
        ∑ s ∈ N1, (2 + if s ∈ Ax then 12 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 14 (pin s) (qout s) = 1 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotB : s ∉ By := fun h => Finset.disjoint_left.mp hdisj14 hs (hBy_sub h)
      have hnotC : s ∉ Cz := fun h => Finset.disjoint_left.mp hdisj16 hs (hCz_sub h)
      have hnotD : s ∉ Dw := fun h => by simp only [Dw] at h; split_ifs at h; simp [s0, Fin.ext_iff] at h; omega; simp at h
      by_cases htx : s ∈ Ax <;> simp [S, htx, hnotB, hnotC, hnotD, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAx_sub, Finset.sum_const, smul_eq_mul, hAx_card]; ring
  have h4_term : ∑ s ∈ N4, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
      5 * N4.card + 6 * y := by
    have h1 : ∑ s ∈ N4, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
        ∑ s ∈ N4, (5 + if s ∈ By then 6 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 14 (pin s) (qout s) = 4 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotA : s ∉ Ax := fun h => Finset.disjoint_left.mp hdisj14 (hAx_sub h) hs
      have hnotC : s ∉ Cz := fun h => Finset.disjoint_left.mp hdisj46 hs (hCz_sub h)
      have hnotD : s ∉ Dw := fun h => by simp only [Dw] at h; split_ifs at h; simp [s0, Fin.ext_iff] at h; omega; simp at h
      by_cases hty : s ∈ By <;> simp [S, hty, hnotA, hnotC, hnotD, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBy_sub, Finset.sum_const, smul_eq_mul, hBy_card]; ring
  have h6_term : ∑ s ∈ N6, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
      7 * N6.card + 2 * z := by
    have h1 : ∑ s ∈ N6, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
        ∑ s ∈ N6, (7 + if s ∈ Cz then 2 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 14 (pin s) (qout s) = 6 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotA : s ∉ Ax := fun h => Finset.disjoint_left.mp hdisj16 (hAx_sub h) hs
      have hnotB : s ∉ By := fun h => Finset.disjoint_left.mp hdisj46 (hBy_sub h) hs
      have hnotD : s ∉ Dw := fun h => by simp only [Dw] at h; split_ifs at h; simp [s0, Fin.ext_iff] at h; omega; simp at h
      by_cases htz : s ∈ Cz <;> simp [S, htz, hnotA, hnotB, hnotD, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hCz_sub, Finset.sum_const, smul_eq_mul, hCz_card]; ring
  rw [hs0_term, h1_term, h4_term, h6_term]; omega

end E64Wave9Agent4
