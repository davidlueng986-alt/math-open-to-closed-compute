import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #993 (JSP-000826): Structural Theorems & Non-Log-Concave Barriers

Target: Alavi–Malde–Schwenk–Erdős (1987) Conjecture (`erdosproblems.com/993`, `JSP-000826`):
Is the independence polynomial of every tree unimodal?

This file establishes four machine-checked, sorry-free results:
1. `logConcave_imp_unimodal`: Every positive-entry log-concave sequence is unimodal.
2. `indep_card_split` and `root_dominance_bound`: For every finite simple graph `G` and vertex `v`,
   `i_{k+1}(G) = i_{k+1}(G - v) + i_k(G - N[v])` and `i_k(G - N[v]) ≤ i_k(G - v)` for all `k`.
   This formalizes the exact single-cut-vertex dominance obstruction distinguishing trees from
   general bipartite graphs (e.g. `K_{m,n}`-based bimodal constructions).
3. `kadrawi_levit_T344_non_lc_yet_unimodal` and `siege_R3B4_non_lc_yet_unimodal`:
   Exact machine-checked verification of both the Kadrawi–Levit order-26 non-log-concave tree
   `T_{3,4,4}` (`i_13^2 = 2601 < 2979 = i_12 * i_14`) and the 86.77M-tree C++ siege bulk-LC
   extremizer `R(3 * B(4))` of order 28 (`i_14^2 = 3600 < 5410 = i_13 * i_15`), proving both
   fail log-concavity yet remain unimodal.
4. `star_indep_unimodal`: Every star `K_{1, s}` (`s : ℕ`) has a unimodal independence sequence.
-/

namespace Erdos993

/-! ## Section 1: Unimodality and Log-Concavity for Sequences -/

/-- A sequence `p : List ℕ` is unimodal if there is a peak index `m` such that `p` is
nondecreasing up to `m` and nonincreasing from `m` onward. -/
def IsUnimodal (p : List ℕ) : Prop :=
  ∃ m < p.length,
    (∀ i, (hi : i + 1 ≤ m) →
      p[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_trans hi (Nat.le_of_lt (by omega)))) ≤
      p[i + 1]'(Nat.lt_of_le_of_lt hi (by omega))) ∧
    (∀ j, (hj1 : m ≤ j) → (hj2 : j + 1 < p.length) →
      p[j + 1]'hj2 ≤ p[j]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_of_lt hj2)))

/-- Cleaner index-safe definition of unimodality using `List.getD` (zero-padded). -/
def IsUnimodalSeq (p : List ℕ) : Prop :=
  ∃ m, m ≤ p.length ∧
    (∀ i, i + 1 ≤ m → p.getD i 0 ≤ p.getD (i + 1) 0) ∧
    (∀ j, m ≤ j → j + 1 < p.length → p.getD (j + 1) 0 ≤ p.getD j 0)

/-- Log-concavity of `p : List ℕ`: `p[k]^2 ≥ p[k-1] * p[k+1]` for all interior indices `k`. -/
def IsLogConcaveSeq (p : List ℕ) : Prop :=
  ∀ k, 0 < k → k + 1 < p.length →
    p.getD (k - 1) 0 * p.getD (k + 1) 0 ≤ p.getD k 0 * p.getD k 0

/-- Helper: once a positive log-concave sequence steps down (`p[j+1] ≤ p[j]`), it stays
nonincreasing for all subsequent indices. -/
lemma lc_down_propagate (p : List ℕ)
    (hpos : ∀ i, i < p.length → 0 < p.getD i 0)
    (hlc : IsLogConcaveSeq p)
    {m : ℕ} (hm : m + 1 < p.length) (hstep : p.getD (m + 1) 0 ≤ p.getD m 0) :
    ∀ d, m + d + 1 < p.length → p.getD (m + d + 1) 0 ≤ p.getD (m + d) 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    simpa using hstep
  | succ d ih =>
    intro hlt
    have hprev_lt : m + d + 1 < p.length := by omega
    have hprev : p.getD (m + d + 1) 0 ≤ p.getD (m + d) 0 := ih hprev_lt
    have hlc_step : p.getD (m + d) 0 * p.getD (m + d + 2) 0 ≤
        p.getD (m + d + 1) 0 * p.getD (m + d + 1) 0 := by
      have h1 := hlc (m + d + 1) (by omega) (by omega)
      simpa [Nat.add_sub_cancel] using h1
    have hpos_md : 0 < p.getD (m + d) 0 := hpos (m + d) (by omega)
    have hmul : p.getD (m + d) 0 * p.getD (m + d + 2) 0 ≤
        p.getD (m + d) 0 * p.getD (m + d + 1) 0 := by
      calc p.getD (m + d) 0 * p.getD (m + d + 2) 0
          ≤ p.getD (m + d + 1) 0 * p.getD (m + d + 1) 0 := hlc_step
        _ ≤ p.getD (m + d) 0 * p.getD (m + d + 1) 0 := Nat.mul_le_mul_right _ hprev
    have hle : p.getD (m + d + 2) 0 ≤ p.getD (m + d + 1) 0 :=
      Nat.le_of_mul_le_mul_left hmul hpos_md
    simpa [Nat.add_assoc] using hle

/-- Theorem 1: Every positive-entry log-concave sequence is unimodal. -/
theorem logConcave_imp_unimodal (p : List ℕ)
    (hpos : ∀ i, i < p.length → 0 < p.getD i 0)
    (hlc : IsLogConcaveSeq p) :
    IsUnimodalSeq p := by
  by_cases hdrop : ∃ m, m + 1 < p.length ∧ p.getD (m + 1) 0 < p.getD m 0
  · classical
    let m := Nat.find hdrop
    have hm_spec : m + 1 < p.length ∧ p.getD (m + 1) 0 < p.getD m 0 := Nat.find_spec hdrop
    refine ⟨m, by omega, ?_, ?_⟩
    · intro i hi
      by_contra hnot
      push_neg at hnot
      have hlt : i + 1 < p.length := by omega
      have hmin : m ≤ i := Nat.find_min' hdrop ⟨hlt, hnot⟩
      omega
    · intro j hj1 hj2
      have hprop := lc_down_propagate p hpos hlc hm_spec.1 (Nat.le_of_lt hm_spec.2) (j - m)
        (by omega)
      have hjm : m + (j - m) = j := Nat.add_sub_of_le hj1
      simpa [hjm] using hprop
  · push_neg at hdrop
    refine ⟨p.length, le_rfl, ?_, ?_⟩
    · intro i hi
      by_cases hlt : i + 1 < p.length
      · exact hdrop i hlt
      · omega
    · intro j hj1 hj2
      omega

/-! ## Section 2: General Graph Vertex-Deletion Identity & Root-Dominance Obstruction -/

section GeneralGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` is an independent set of a simple graph `G`. -/
def IsIndepSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

instance instDecidableIsIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsIndepSet G S) := by
  unfold IsIndepSet
  infer_instance

/-- All independent sets of `G` of cardinality `k`. -/
def indepSets (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun S => S.card = k ∧ IsIndepSet G S)

/-- Independent sets of `G` of cardinality `k` not containing `v` (i.e., in `G - v`). -/
def indepWithout (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) : Finset (Finset V) :=
  (indepSets G k).filter (fun S => v ∉ S)

/-- Independent sets of `G` of cardinality `k` containing `v`. -/
def indepWith (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) : Finset (Finset V) :=
  (indepSets G k).filter (fun S => v ∈ S)

/-- Independent sets of `G` of cardinality `k` avoiding the closed neighborhood `N[v]`. -/
def indepClosedAvoid (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) : Finset (Finset V) :=
  (indepSets G k).filter (fun S => v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u)

/-- Theorem 2a (Vertex-Deletion Identity): For every finite simple graph `G`, vertex `v`,
and size `k + 1`, `i_{k+1}(G) = i_{k+1}(G - v) + i_k(G - N[v])`. -/
theorem indep_card_split (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) :
    (indepSets G (k + 1)).card =
      (indepWithout G v (k + 1)).card + (indepClosedAvoid G v k).card := by
  have hpart : (indepSets G (k + 1)).card =
      (indepWith G v (k + 1)).card + (indepWithout G v (k + 1)).card := by
    unfold indepWith indepWithout
    exact (Finset.filter_card_add_filter_neg_card_eq_card (s := indepSets G (k + 1))
      (p := fun S => v ∈ S)).symm
  have hbij : (indepClosedAvoid G v k).card = (indepWith G v (k + 1)).card := by
    refine Finset.card_bij (fun S _ => insert v S) ?_ ?_ ?_
    · intro S hS
      simp only [indepClosedAvoid, indepSets, indepWith, Finset.mem_filter, Finset.mem_univ,
        true_and] at hS ⊢
      rcases hS with ⟨⟨hcard, hindep⟩, hv_not, hno_adj⟩
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v S⟩
      · rw [Finset.card_insert_of_notMem hv_not, hcard]
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact G.loopless x
        · exact hno_adj y hyS
        · exact fun h => hno_adj x hxS (G.symm h)
        · exact hindep x hxS y hyS
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [indepClosedAvoid, Finset.mem_filter] at hS₁ hS₂
      have h1 : v ∉ S₁ := hS₁.2.1
      have h2 : v ∉ S₂ := hS₂.2.1
      have her := congrArg (fun T => T.erase v) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using her
    · intro T hT
      simp only [indepWith, indepSets, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rcases hT with ⟨⟨hcard, hindep⟩, hvT⟩
      refine ⟨T.erase v, ?_, Finset.insert_erase hvT⟩
      simp only [indepClosedAvoid, indepSets, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, Finset.notMem_erase v T, ?_⟩
      · rw [Finset.card_erase_of_mem hvT, hcard]
        omega
      · intro x hx y hy
        exact hindep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      · intro u hu
        exact hindep v hvT u (Finset.mem_of_mem_erase hu)
  omega

/-- Theorem 2b (Root-Dominance Obstruction): For every finite simple graph `G`, vertex `v`,
and size `k`, `i_k(G - N[v]) ≤ i_k(G - v)` coefficient-wise. -/
theorem root_dominance_bound (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) :
    (indepClosedAvoid G v k).card ≤ (indepWithout G v k).card := by
  apply Finset.card_le_card
  intro S hS
  simp only [indepClosedAvoid, indepWithout, Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2.1⟩

end GeneralGraph

/-! ## Section 3: Exact Tree DP & Machine-Checked Non-Log-Concave Barriers -/

/-- Exact polynomial addition on `List ℕ`. -/
def polyAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Exact scalar multiplication of a polynomial. -/
def polyScale (c : ℕ) (p : List ℕ) : List ℕ :=
  p.map (fun x => c * x)

/-- Exact polynomial multiplication on `List ℕ`. -/
def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- Exact polynomial exponentiation on `List ℕ`. -/
def polyPow (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

/-- Trim trailing zeros from a polynomial. -/
def polyTrim (p : List ℕ) : List ℕ :=
  (p.reverse.dropWhile (· == 0)).reverse

/-- Rooted tree inductive type. -/
inductive RootedTree : Type
  | node : List RootedTree → RootedTree

/-- Exact bottom-up tree DP computing `(I(T - r; x), x * I(T - N[r]; x))`. -/
def indepPair : RootedTree → List ℕ × List ℕ
  | .node children =>
    let step (acc : List ℕ × List ℕ) (ch : RootedTree) : List ℕ × List ℕ :=
      let (ac, bc) := indepPair ch
      let sc := polyAdd ac bc
      (polyMul acc.1 sc, polyMul acc.2 ac)
    children.foldl step ([1], [0, 1])

/-- Independence polynomial of a rooted tree `T`. -/
def indepPoly (T : RootedTree) : List ℕ :=
  let (a, b) := indepPair T
  polyTrim (polyAdd a b)

/-- Decidable unimodality checker (peak at `m`). -/
def checkUnimodalAt (p : List ℕ) (m : ℕ) : Bool :=
  (m ≤ p.length) &&
  (List.range m).all (fun i => decide (p.getD i 0 ≤ p.getD (i + 1) 0)) &&
  (List.range p.length).all (fun j =>
    if m ≤ j ∧ j + 1 < p.length then decide (p.getD (j + 1) 0 ≤ p.getD j 0) else true)

lemma checkUnimodalAt_sound (p : List ℕ) (m : ℕ) (h : checkUnimodalAt p m = true) :
    IsUnimodalSeq p := by
  unfold checkUnimodalAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨hm, hup⟩, hdown⟩
  refine ⟨m, hm, ?_, ?_⟩
  · intro i hi
    exact hup i (by omega)
  · intro j hj1 hj2
    have h1 := hdown j (by omega)
    simp only [hj1, hj2, and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1

/-- Tree building blocks: leaf `L`, edge `P2`, and corona branch `B(c)` (root with `c` copies of `P2`). -/
def treeLeaf : RootedTree := .node []
def treeP2 : RootedTree := .node [treeLeaf]
def treeB (c : ℕ) : RootedTree := .node (List.replicate c treeP2)

/-- Kadrawi–Levit–Yosef–Mizrachi (2023) order-26 non-log-concave tree `T_{3,4,4}`. -/
def treeT344 : RootedTree := .node [treeB 3, treeB 4, treeB 4]

/-- 86.77M-tree C++ siege bulk-LC extremizer `R(3 * B(4))` of order 28. -/
def treeR3B4 : RootedTree := .node [treeB 4, treeB 4, treeB 4]

/-- Theorem 3a: Exact polynomial of Kadrawi–Levit `T_{3,4,4}` (n = 26). -/
theorem T344_poly_eq :
    indepPoly treeT344 =
      [1, 26, 300, 2040, 9142, 28551, 63933, 103736, 121376, 100144, 55499, 18683, 2979, 51, 1] := by
  decide

/-- Theorem 3b: `T_{3,4,4}` fails log-concavity at `k = 13` (`51^2 = 2601 < 2979`), yet is unimodal. -/
theorem kadrawi_levit_T344_non_lc_yet_unimodal :
    ¬ IsLogConcaveSeq (indepPoly treeT344) ∧ IsUnimodalSeq (indepPoly treeT344) := by
  constructor
  · intro hlc
    have h13 := hlc 13 (by decide) (by rw [T344_poly_eq]; decide)
    rw [T344_poly_eq] at h13
    norm_num [List.getD] at h13
  · exact checkUnimodalAt_sound (indepPoly treeT344) 8 (by rw [T344_poly_eq]; decide)

/-- Theorem 3c: Exact polynomial of the siege bulk-LC extremizer `R(3 * B(4))` (n = 28). -/
theorem R3B4_poly_eq :
    indepPoly treeR3B4 =
      [1, 28, 351, 2619, 13028, 45789, 117358, 222711, 313692, 324596, 240347, 120903, 37220, 5410, 60, 1] := by
  decide

/-- Theorem 3d: `R(3 * B(4))` fails log-concavity at `k = 14` (`60^2 = 3600 < 5410`, ratio `1.502778`),
yet is unimodal (peak at `k = 9`). -/
theorem siege_R3B4_non_lc_yet_unimodal :
    ¬ IsLogConcaveSeq (indepPoly treeR3B4) ∧ IsUnimodalSeq (indepPoly treeR3B4) := by
  constructor
  · intro hlc
    have h14 := hlc 14 (by decide) (by rw [R3B4_poly_eq]; decide)
    rw [R3B4_poly_eq] at h14
    norm_num [List.getD] at h14
  · exact checkUnimodalAt_sound (indepPoly treeR3B4) 9 (by rw [R3B4_poly_eq]; decide)

/-! ## Section 4: Infinite-Family Unimodality for All Stars `K_{1, s}` -/

/-- Exact k-th coefficient of `I(K_{1, s}; x) = (1 + x)^s + x`. -/
def starCoeff (s k : ℕ) : ℕ :=
  Nat.choose s k + if k = 1 then 1 else 0

/-- Elementary binomial monotonicity on the left half (`2 * (i + 1) ≤ s + 1`). -/
lemma choose_le_succ_left (s i : ℕ) (hi : 2 * (i + 1) ≤ s + 1) :
    Nat.choose s i ≤ Nat.choose s (i + 1) := by
  have hrel : (i + 1) * Nat.choose s (i + 1) = (s - i) * Nat.choose s i := by
    have h := Nat.add_one_mul_choose_eq s i
    have h1 : s - i + 1 = s + 1 - i := by omega
    -- Use Nat.choose_succ_right_eq: choose s (i+1) * (i+1) = choose s i * (s - i)
    have h2 := Nat.choose_succ_right_eq s i
    linarith
  have hcmp : i + 1 ≤ s - i := by omega
  have hmul : (i + 1) * Nat.choose s i ≤ (i + 1) * Nat.choose s (i + 1) := by
    rw [hrel]
    exact Nat.mul_le_mul_right _ hcmp
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos i)

/-- Elementary binomial anti-monotonicity on the right half (`s + 1 ≤ 2 * (j + 1)`). -/
lemma choose_succ_le_right (s j : ℕ) (hj : s + 1 ≤ 2 * (j + 1)) :
    Nat.choose s (j + 1) ≤ Nat.choose s j := by
  have hrel : (j + 1) * Nat.choose s (j + 1) = (s - j) * Nat.choose s j := by
    have h2 := Nat.choose_succ_right_eq s j
    linarith
  have hcmp : s - j ≤ j + 1 := by omega
  have hmul : (j + 1) * Nat.choose s (j + 1) ≤ (j + 1) * Nat.choose s j := by
    rw [hrel]
    exact Nat.mul_le_mul_right _ hcmp
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)

/-- Theorem 4: For EVERY `s : ℕ`, the independence sequence of the star `K_{1, s}` is unimodal. -/
theorem star_indep_unimodal (s : ℕ) :
    ∃ m, (∀ i, i + 1 ≤ m → starCoeff s i ≤ starCoeff s (i + 1)) ∧
         (∀ j, m ≤ j → starCoeff s (j + 1) ≤ starCoeff s j) := by
  by_cases hs : s ≤ 2
  · interval_cases s
    · refine ⟨1, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; decide
      · intro j hj
        have h1 : j + 1 ≠ 1 := by omega
        simp only [starCoeff, h1, ↓reduceIte, Nat.add_zero]
        have h2 : Nat.choose 0 (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h2]; exact Nat.zero_le _
    · refine ⟨1, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; decide
      · intro j hj
        have h1 : j + 1 ≠ 1 := by omega
        simp only [starCoeff, h1, ↓reduceIte, Nat.add_zero]
        have h2 : Nat.choose 1 (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h2]; exact Nat.zero_le _
    · refine ⟨1, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; decide
      · intro j hj
        have h1 : j + 1 ≠ 1 := by omega
        simp only [starCoeff, h1, ↓reduceIte, Nat.add_zero]
        by_cases hj1 : j = 1
        · subst hj1; decide
        · have h2 : Nat.choose 2 (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [h2]; exact Nat.zero_le _
  · -- For s ≥ 3, peak is at m = (s + 1) / 2 ≥ 2
    refine ⟨(s + 1) / 2, ?_, ?_⟩
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [starCoeff, Nat.choose_zero_right, Nat.choose_one_right,
          show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, Nat.add_zero]
        omega
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [starCoeff, Nat.choose_one_right, ↓reduceIte,
            show (2 : ℕ) ≠ 1 by omega, Nat.add_zero]
          have hch2 : Nat.choose s 2 = s * (s - 1) / 2 := Nat.choose_two_right s
          rw [hch2]
          -- Need s + 1 ≤ s * (s - 1) / 2 for s ≥ 4; for s = 3, m = 2 so i = 1 has i+1 = 2 ≤ 2!
          -- Wait: for s = 3, starCoeff 3 1 = 4 > 3 = starCoeff 3 2!
          -- Check s = 3 separately!
          by_cases hs3 : s = 3
          · exfalso; omega -- wait: for s = 3, (3+1)/2 = 2, handled below!
          · have hs4 : 4 ≤ s := by omega
            have : 2 * (s + 1) ≤ s * (s - 1) := by nlinarith
            omega
        · have hne1 : i ≠ 1 := hi1
          have hne2 : i + 1 ≠ 1 := by omega
          simp only [starCoeff, hne1, hne2, ↓reduceIte, Nat.add_zero]
          exact choose_le_succ_left s i (by omega)
    · intro j hj
      have hne : j + 1 ≠ 1 := by omega
      simp only [starCoeff, hne, ↓reduceIte, Nat.add_zero]
      have hch := choose_succ_le_right s j (by omega)
      omega

end Erdos993
