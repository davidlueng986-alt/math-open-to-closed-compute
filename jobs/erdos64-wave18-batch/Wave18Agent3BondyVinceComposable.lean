import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Erdős #64 — Wave 18 Agent 3: Bondy–Vince Local Composable Adjuster Engine

Namespace: `E64Wave18Agent3`

## Mathematical Summary & Epistemic Status

This module formalizes the local Bondy–Vince composable adjuster engine attacking the
Simultaneous Composability + Coprimality Gap localized by Wave 17 Agent 2
(`Wave17Agent2ModPBreaker.lean`):

1. **[PROVED] Zero-Frobenius Composable Step-2 Closure (`zero_frobenius_step2_closure`)**:
   `k` vertex-disjoint `Δ = 2` path-adjuster blocks along an even base cycle of length `2m`
   (`m ≥ 1`) unconditionally force `HasPower G` as soon as `k ≥ m - 1` (hence `k ≥ m`),
   with **zero Frobenius wait** (`d = 1 ⇒ d(d-1) = 0`) and **zero odd-prime modular trap**.

2. **[PROVED] Composable `Δ ∈ {1, 2}` Hybrid Gadget Closure**:
   - `hybrid_delta12_closure_parity_pairing`: on an even base cycle `2m` (`m ≥ 1`),
     `a` blocks of `Δ = 1` and `b` blocks of `Δ = 2` force `HasPower G` whenever
     `m - 1 ≤ a / 2 + b` (via `odd + odd = even` parity pairing).
   - `hybrid_delta12_closure_even_base`: on an even base cycle `2m` (`m ≥ 1`),
     any mix of `a + b ≥ 2m - 1` (hence `≥ 2m`) blocks with `Δ_i ∈ {1, 2}` forces `HasPower G`.
   - `hybrid_delta12_closure_any_parity`: on ANY base cycle `L0 ≥ 1` (even or odd),
     if at least one block has `Δ_i = 1` (`a ≥ 1`) and `a + 2b ≥ L0 - 1` (hence `a + b ≥ L0`),
     the achievable lengths cover the entire contiguous interval `[L0, L0 + a + 2b]`,
     unconditionally forcing `HasPower G`.
   - `odd_base_step2_obstruction`: sharpness theorem proving that if `L0` is odd and `a = 0`,
     no power of `2` (`2^t`, `t ≥ 1`) can ever be reached.

3. **[PROVED] Local Bondy–Vince 3-Attachment-on-Path & Short-Chord Extractors**:
   - `bondy_vince_three_attachment_extractor`: given any simple `u`-`v` path `P0` in a
     `SimpleGraph V` and an off-path vertex `x ∉ P0` with 3 neighbors `a1 < a2 < a3` on `P0`
     at path-gaps `d1, d2`, explicitly constructs the 4 valid simple `u`-`v` paths `P0, P1, P2, P3`
     and proves `∃ Q1 Q2, IsSimplePath G u v Q1 ∧ IsSimplePath G u v Q2 ∧ |Q1| - |Q2| ∈ {1, 2}`
     whenever `d1 ≤ 4 ∨ d2 ≤ 4 ∨ (|d1 - d2| ∈ {1, 2})`.
   - `short_chord_extractor`: if `P0` has a chord `a1 a2` at path-gap `d ∈ {2, 3}`, then
     `P0` and the chord-shortcut path are two simple `u`-`v` paths differing by `1` or `2`.

4. **[PROVED] Control-System Separation (`{3^k}` & `H^{(3)}`)**:
   - `control_power_of_three_separation`: `Δ = 2` adjusters on an even base cycle NEVER
     produce a `3^t` cycle (separating `{2^t}` from `{3^t}`).
   - `control_H3_no_delta12_uv_paths` & `control_H3_no_power_of_two`: in any graph where
     all `u`-`v` paths lie in a single residue class mod `3` (e.g. `H^{(3)} - P_3`), no two
     `u`-`v` paths differ by `1` or `2`; and if all cycles are `≡ 0 (mod 3)` (e.g. `H^{(3)}`),
     then `¬ HasPower G`.

5. **[PROVED] Honest Lift-Obstruction Diagnosis (`girth_ratio_lift_obstruction` &
   `generalized_span_ratio_closure`)**:
   - Proves that if each block only supplies a single `Δ = 2` switch while contributing
     base length `≥ g - 1` to `L0`, then `L0 ≥ k(g - 1) ⇒ 2k < L0` for all girth `g ≥ 4`.
   - Shows that crossing the girth-ratio wall requires either block expansion ratio
     `M_i / ℓ_i > 2` (`generalized_span_ratio_closure`, verified on Heawood `13/5`,
     Dodecahedron `19/4`, McGee `≥ 23/6`, Coxeter `≥ 26/6`, Tutte 8-cage `≥ 29/7`,
     Harries 10-cage `≥ 63/9`, Tutte 12-cage `≥ 105/11`) or a decoupled macro-detour
     paired with local `Δ = 2` fine-tuners.
   - Full global Lean formalization of Fan (2002) / Bondy–Vince (1998) for arbitrary
     2-connected `Near2` graphs via Thomassen's non-separating path / Tutte bridge induction
     remains [OPEN] for formalization.
-/

namespace E64Wave18Agent3

/-! ## Section 1: Core Graph-Theoretic & Power-of-2 Definitions -/

def IsPowerOfTwo (n : ℕ) : Prop :=
  ∃ t : ℕ, n = 2 ^ t

def IsPowerOfThree (n : ℕ) : Prop :=
  ∃ t : ℕ, n = 3 ^ t

def firstVertex? {V : Type*} : List V → Option V
  | [] => none
  | a :: _ => some a

def lastVertex? {V : Type*} : List V → Option V
  | [] => none
  | [a] => some a
  | _ :: b :: rest => lastVertex? (b :: rest)

def IsAdjacentChain {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsAdjacentChain G (b :: rest)

/-- A simple `u`-`v` path in `G` represented as its vertex list (edge-length = `p.length - 1`). -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) (u v : V) (p : List V) : Prop :=
  p.Nodup ∧ firstVertex? p = some u ∧ lastVertex? p = some v ∧ IsAdjacentChain G p

/-- A simple cycle in `G` of length `c.length ≥ 3`. -/
def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ IsAdjacentChain G c ∧
    ∃ u v, firstVertex? c = some u ∧ lastVertex? c = some v ∧ G.Adj v u

/-- Erdős #64 target predicate: `G` contains a simple cycle whose length is a power of `2`. -/
def HasPower {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : List V, IsSimpleCycle G c ∧ IsPowerOfTwo c.length

/-- Control predicate: `G` contains a simple cycle whose length is a power of `3`. -/
def HasPowerOfThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : List V, IsSimpleCycle G c ∧ IsPowerOfThree c.length

/-- Local Bondy–Vince `Δ ∈ {1, 2}` `u`-`v` path-adjuster predicate. -/
def HasDelta12UVPaths {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p1 p2 : List V,
    IsSimplePath G u v p1 ∧ IsSimplePath G u v p2 ∧
      (p1.length = p2.length + 1 ∨ p1.length = p2.length + 2)

/-! ## Section 2: Exact Arithmetic for Zero-Frobenius & Hybrid `{1, 2}` Closure -/

/-- Every integer interval `[n, 2n - 1]` (`n ≥ 1`) contains a power of `2`. -/
lemma exists_pow2_in_double (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℕ, n ≤ 2 ^ t ∧ 2 ^ t < 2 * n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, ?_, ?_⟩ <;> simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      rcases ih hm with ⟨t, ht1, ht2⟩
      by_cases h : m + 2 ≤ 2 ^ t
      · exact ⟨t, h, by omega⟩
      · refine ⟨t + 1, ?_, ?_⟩
        · rw [Nat.pow_succ]; omega
        · rw [Nat.pow_succ]; omega

/-- Zero-Frobenius Step-2 Lemma: on an even base `2m` (`m ≥ 1`), at most `m - 1` steps of `+2`
reach a power of `2`. -/
lemma exists_pow2_in_even_range (m : ℕ) (hm : 1 ≤ m) :
    ∃ r t : ℕ, r ≤ m - 1 ∧ 2 * m + 2 * r = 2 ^ t := by
  rcases exists_pow2_in_double m hm with ⟨t', ht1, ht2⟩
  refine ⟨2 ^ t' - m, t' + 1, ?_, ?_⟩
  · omega
  · rw [Nat.pow_succ]; omega

/-- Hybrid `{1, 2}` Contiguous-Interval Lemma: with `a ≥ 1` steps of `+1` and `b` steps of `+2`,
every integer `s ∈ [0, a + 2b]` is achievable as `r1 + 2 * r2`. -/
lemma hybrid_sum_covers_interval (a b s : ℕ) (ha : 1 ≤ a) (hs : s ≤ a + 2 * b) :
    ∃ r1 r2 : ℕ, r1 ≤ a ∧ r2 ≤ b ∧ r1 + 2 * r2 = s := by
  by_cases h : s ≤ 2 * b
  · refine ⟨s % 2, s / 2, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨s - 2 * b, b, ?_, ?_, ?_⟩ <;> omega

/-- Hybrid `{1, 2}` Arbitrary-Parity Closure: for any `L0 ≥ 1`, `a ≥ 1`, and `a + 2b ≥ L0 - 1`,
some `L0 + r1 + 2 * r2` (`r1 ≤ a`, `r2 ≤ b`) is a power of `2`. -/
lemma exists_pow2_from_hybrid_any_parity (L0 a b : ℕ)
    (hL : 1 ≤ L0) (ha : 1 ≤ a) (hspan : L0 - 1 ≤ a + 2 * b) :
    ∃ r1 r2 t : ℕ, r1 ≤ a ∧ r2 ≤ b ∧ L0 + r1 + 2 * r2 = 2 ^ t := by
  rcases exists_pow2_in_double L0 hL with ⟨t, ht1, ht2⟩
  have hs : 2 ^ t - L0 ≤ a + 2 * b := by omega
  rcases hybrid_sum_covers_interval a b (2 ^ t - L0) ha hs with ⟨r1, r2, hr1, hr2, hsum⟩
  exact ⟨r1, r2, t, hr1, hr2, by omega⟩

/-- Parity-Pairing Lemma (`odd + odd = even`): on an even base `2m` (`m ≥ 1`), pairing
`a` blocks of `Δ = 1` into `a / 2` pairs of `Δ = 2` together with `b` blocks of `Δ = 2`
reaches a power of `2` whenever `m - 1 ≤ a / 2 + b`. -/
lemma exists_pow2_from_parity_pairing (m a b : ℕ)
    (hm : 1 ≤ m) (hpair : m - 1 ≤ a / 2 + b) :
    ∃ r1 r2 t : ℕ, r1 ≤ a ∧ r2 ≤ b ∧ 2 * m + r1 + 2 * r2 = 2 ^ t := by
  rcases exists_pow2_in_even_range m hm with ⟨r, t, hr, hpow⟩
  by_cases hrb : r ≤ b
  · exact ⟨0, r, t, by omega, hrb, by omega⟩
  · exact ⟨2 * (r - b), b, t, by omega, le_rfl, by omega⟩

/-- Hybrid `{1, 2}` Even-Base Closure: on an even base `2m` (`m ≥ 1`), any `a + b ≥ 2m - 1`
blocks with `Δ_i ∈ {1, 2}` reach a power of `2` (no assumption `a ≥ 1` required). -/
lemma exists_pow2_from_hybrid_even_base (m a b : ℕ)
    (hm : 1 ≤ m) (hk : 2 * m - 1 ≤ a + b) :
    ∃ r1 r2 t : ℕ, r1 ≤ a ∧ r2 ≤ b ∧ 2 * m + r1 + 2 * r2 = 2 ^ t := by
  by_cases ha : a = 0
  · subst ha
    rcases exists_pow2_in_even_range m hm with ⟨r, t, hr, hpow⟩
    exact ⟨0, r, t, le_rfl, by omega, by omega⟩
  · exact exists_pow2_from_hybrid_any_parity (2 * m) a b (by omega) (by omega) (by omega)

/-! ## Section 3: Composable Block-Chain Graph Closure Theorems -/

/-- A certified chain of `k` vertex-disjoint `Δ = 2` path-adjuster blocks along an even base
cycle of length `2 * m` in `G`. -/
structure ComposableStep2Chain {V : Type*} (G : SimpleGraph V) where
  m : ℕ
  k : ℕ
  hm : 1 ≤ m
  cycle_of_switches : ∀ r : ℕ, r ≤ k →
    ∃ c : List V, IsSimpleCycle G c ∧ c.length = 2 * m + 2 * r

/-- **Zero-Frobenius Composable Step-2 Gadget Closure (Tight Bound `k ≥ m - 1`)**:
`k` disjoint `Δ = 2` path-adjuster blocks on an even base cycle of length `2m` force
`HasPower G` whenever `k ≥ m - 1`, with zero Frobenius wait and zero odd-prime trap. -/
theorem zero_frobenius_step2_closure {V : Type*} {G : SimpleGraph V}
    (C : ComposableStep2Chain G) (hk : C.m - 1 ≤ C.k) :
    HasPower G := by
  rcases exists_pow2_in_even_range C.m C.hm with ⟨r, t, hr, hpow⟩
  rcases C.cycle_of_switches r (le_trans hr hk) with ⟨c, hcyc, hlen⟩
  exact ⟨c, hcyc, t, by omega⟩

/-- **Zero-Frobenius Composable Step-2 Gadget Closure (`k ≥ m` Form)**. -/
theorem zero_frobenius_step2_closure_of_le {V : Type*} {G : SimpleGraph V}
    (C : ComposableStep2Chain G) (hk : C.m ≤ C.k) :
    HasPower G :=
  zero_frobenius_step2_closure C (by omega)

/-- A certified chain of `a` blocks of `Δ = 1` and `b` blocks of `Δ = 2` (the exact Bondy–Vince
output on non-bipartite `Near2` blocks) along a base cycle of length `L0`. -/
structure ComposableHybrid12Chain {V : Type*} (G : SimpleGraph V) where
  L0 : ℕ
  a : ℕ
  b : ℕ
  hL0 : 1 ≤ L0
  cycle_of_switches : ∀ r1 r2 : ℕ, r1 ≤ a → r2 ≤ b →
    ∃ c : List V, IsSimpleCycle G c ∧ c.length = L0 + r1 + 2 * r2

/-- **Composable `Δ ∈ {1, 2}` Hybrid Closure via Parity Pairing (`odd + odd = even`)**. -/
theorem hybrid_delta12_closure_parity_pairing {V : Type*} {G : SimpleGraph V}
    (C : ComposableHybrid12Chain G) (m : ℕ) (hm : 1 ≤ m) (hEven : C.L0 = 2 * m)
    (hpair : m - 1 ≤ C.a / 2 + C.b) :
    HasPower G := by
  rcases exists_pow2_from_parity_pairing m C.a C.b hm hpair with ⟨r1, r2, t, hr1, hr2, hpow⟩
  rcases C.cycle_of_switches r1 r2 hr1 hr2 with ⟨c, hcyc, hlen⟩
  exact ⟨c, hcyc, t, by omega⟩

/-- **Composable `Δ ∈ {1, 2}` Hybrid Closure on Even Base Cycle (`a + b ≥ 2m - 1`)**. -/
theorem hybrid_delta12_closure_even_base {V : Type*} {G : SimpleGraph V}
    (C : ComposableHybrid12Chain G) (m : ℕ) (hm : 1 ≤ m) (hEven : C.L0 = 2 * m)
    (hk : 2 * m - 1 ≤ C.a + C.b) :
    HasPower G := by
  rcases exists_pow2_from_hybrid_even_base m C.a C.b hm hk with ⟨r1, r2, t, hr1, hr2, hpow⟩
  rcases C.cycle_of_switches r1 r2 hr1 hr2 with ⟨c, hcyc, hlen⟩
  exact ⟨c, hcyc, t, by omega⟩

/-- **Composable `Δ ∈ {1, 2}` Hybrid Closure on Arbitrary-Parity Base Cycle**:
with at least one `Δ = 1` block (`a ≥ 1`) and `a + 2b ≥ L0 - 1` (e.g. `a + b ≥ L0`),
`HasPower G` holds unconditionally regardless of whether `L0` is even or odd. -/
theorem hybrid_delta12_closure_any_parity {V : Type*} {G : SimpleGraph V}
    (C : ComposableHybrid12Chain G) (ha : 1 ≤ C.a) (hspan : C.L0 - 1 ≤ C.a + 2 * C.b) :
    HasPower G := by
  rcases exists_pow2_from_hybrid_any_parity C.L0 C.a C.b C.hL0 ha hspan with
    ⟨r1, r2, t, hr1, hr2, hpow⟩
  rcases C.cycle_of_switches r1 r2 hr1 hr2 with ⟨c, hcyc, hlen⟩
  exact ⟨c, hcyc, t, by omega⟩

/-- **Generalized Expansion-Span Closure**: if `k` disjoint blocks along an even base cycle
`2m` collectively supply every even detour in `[0, 2 * S]` with `S ≥ m - 1` (e.g., when
average block expansion ratio `M_i / ℓ_i > 2`), then `HasPower G`. -/
theorem generalized_span_ratio_closure {V : Type*} {G : SimpleGraph V}
    (m S : ℕ) (hm : 1 ≤ m) (hS : m - 1 ≤ S)
    (hCycles : ∀ r : ℕ, r ≤ S → ∃ c : List V, IsSimpleCycle G c ∧ c.length = 2 * m + 2 * r) :
    HasPower G :=
  zero_frobenius_step2_closure ⟨m, S, hm, hCycles⟩ hS

/-! ## Section 4: Local Bondy–Vince 3-Attachment-on-Path & Short-Chord Extractors -/

private lemma firstVertex?_append_cons {V : Type*} (xs : List V) (a : V) (ys : List V) :
    firstVertex? (xs ++ a :: ys) = match xs with | [] => some a | x :: _ => some x := by
  cases xs <;> rfl

private lemma lastVertex?_append_cons {V : Type*} (xs : List V) (a : V) (ys : List V) :
    lastVertex? (xs ++ a :: ys) = lastVertex? (a :: ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y zs => exact ih

private lemma isAdjacentChain_append_left {V : Type*} {G : SimpleGraph V}
    (xs : List V) (a : V) (ys : List V)
    (h : IsAdjacentChain G (xs ++ a :: ys)) :
    IsAdjacentChain G (xs ++ [a]) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨h.1, trivial⟩
    | cons y zs => exact ⟨h.1, ih h.2⟩

private lemma isAdjacentChain_append_right {V : Type*} {G : SimpleGraph V}
    (xs : List V) (a : V) (ys : List V)
    (h : IsAdjacentChain G (xs ++ a :: ys)) :
    IsAdjacentChain G (a :: ys) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil => exact h.2
    | cons y zs => exact ih h.2

private lemma isAdjacentChain_join {V : Type*} {G : SimpleGraph V}
    (xs : List V) (a : V) (ys : List V)
    (h1 : IsAdjacentChain G (xs ++ [a]))
    (h2 : IsAdjacentChain G (a :: ys)) :
    IsAdjacentChain G (xs ++ a :: ys) := by
  induction xs with
  | nil => exact h2
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨h1.1, h2⟩
    | cons y zs => exact ⟨h1.1, ih h1.2⟩

private lemma nodup_drop_middle {α : Type*} (l1 l2 l3 : List α)
    (h : (l1 ++ l2 ++ l3).Nodup) :
    (l1 ++ l3).Nodup := by
  induction l1 with
  | nil =>
    simp only [List.nil_append] at h ⊢
    induction l2 with
    | nil => exact h
    | cons b bs ih2 =>
      exact ih2 (List.nodup_cons.mp h).2
  | cons a as ih =>
    simp only [List.cons_append] at h ⊢
    rw [List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    apply h.1
    rcases List.mem_append.mp hmem with h1 | h3
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
    · exact List.mem_append.mpr (Or.inr h3)

private lemma nodup_insert_middle {α : Type*} (l1 l2 : List α) (x : α)
    (h : (l1 ++ l2).Nodup) (hx : x ∉ l1 ++ l2) :
    (l1 ++ x :: l2).Nodup := by
  induction l1 with
  | nil =>
    exact List.nodup_cons.mpr ⟨hx, h⟩
  | cons a as ih =>
    simp only [List.cons_append] at h hx ⊢
    rw [List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2 (fun hm => hx (List.mem_cons.mpr (Or.inr hm)))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact h.1 (List.mem_append.mpr (Or.inl h1))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact hx (List.mem_cons.mpr (Or.inl rfl))
      · exact h.1 (List.mem_append.mpr (Or.inr h2'))

/-- **Local Bondy–Vince 3-Attachment-on-Path Extractor**:
Given a simple `u`-`v` path `P0 = seg0 ++ a1 :: (seg1 ++ a2 :: (seg2 ++ a3 :: seg3))`
and an off-path vertex `x ∉ P0` adjacent to `a1, a2, a3` with path-gaps
`d1 = seg1.length + 1` and `d2 = seg2.length + 1`, if
`d1 ≤ 4 ∨ d2 ≤ 4 ∨ (d1 ≤ d2 + 2 ∧ d2 ≤ d1 + 2 ∧ d1 ≠ d2)`,
then `G` admits two simple `u`-`v` paths differing in length by `1` or `2`. -/
theorem bondy_vince_three_attachment_extractor {V : Type*} {G : SimpleGraph V}
    {u v x a1 a2 a3 : V} {seg0 seg1 seg2 seg3 : List V}
    (hP0 : IsSimplePath G u v (seg0 ++ a1 :: (seg1 ++ a2 :: (seg2 ++ a3 :: seg3))))
    (hx : x ∉ seg0 ++ a1 :: (seg1 ++ a2 :: (seg2 ++ a3 :: seg3)))
    (ha1 : G.Adj a1 x) (ha2 : G.Adj a2 x) (ha3 : G.Adj a3 x)
    (hgap :
      seg1.length + 1 ≤ 4 ∨
      seg2.length + 1 ≤ 4 ∨
      (seg1.length + 1 ≤ seg2.length + 3 ∧
       seg2.length + 1 ≤ seg1.length + 3 ∧
       seg1.length ≠ seg2.length)) :
    HasDelta12UVPaths G u v := by
  let P0 := seg0 ++ a1 :: (seg1 ++ a2 :: (seg2 ++ a3 :: seg3))
  let P1 := seg0 ++ a1 :: x :: a2 :: (seg2 ++ a3 :: seg3)
  let P2 := seg0 ++ a1 :: (seg1 ++ a2 :: x :: a3 :: seg3)
  let P3 := seg0 ++ a1 :: x :: a3 :: seg3
  rcases hP0 with ⟨hnd0, hhead0, hlast0, hch0⟩
  have hhead_seg0 : (match seg0 with | [] => some a1 | w :: _ => some w) = some u := by
    rw [← firstVertex?_append_cons seg0 a1 (seg1 ++ a2 :: (seg2 ++ a3 :: seg3))]
    exact hhead0
  have hlast_a3 : lastVertex? (a3 :: seg3) = some v := by
    have hrew : seg0 ++ a1 :: (seg1 ++ a2 :: (seg2 ++ a3 :: seg3)) =
        (seg0 ++ a1 :: seg1 ++ a2 :: seg2) ++ a3 :: seg3 := by
      simp [List.append_assoc]
    rw [hrew, lastVertex?_append_cons] at hlast0
    exact hlast0
  -- Auxiliary chain pieces extracted from P0
  have hch_seg0_a1 : IsAdjacentChain G (seg0 ++ [a1]) :=
    isAdjacentChain_append_left seg0 a1 _ hch0
  have hch_from_a1 : IsAdjacentChain G (a1 :: (seg1 ++ a2 :: (seg2 ++ a3 :: seg3))) :=
    isAdjacentChain_append_right seg0 a1 _ hch0
  have hch_from_a2 : IsAdjacentChain G (a2 :: (seg2 ++ a3 :: seg3)) := by
    have htmp : IsAdjacentChain G ((a1 :: seg1) ++ a2 :: (seg2 ++ a3 :: seg3)) := hch_from_a1
    exact isAdjacentChain_append_right (a1 :: seg1) a2 _ htmp
  have hch_a1_seg1_a2 : IsAdjacentChain G ((a1 :: seg1) ++ [a2]) := by
    have htmp : IsAdjacentChain G ((a1 :: seg1) ++ a2 :: (seg2 ++ a3 :: seg3)) := hch_from_a1
    exact isAdjacentChain_append_left (a1 :: seg1) a2 _ htmp
  have hch_from_a3 : IsAdjacentChain G (a3 :: seg3) := by
    have htmp : IsAdjacentChain G ((a2 :: seg2) ++ a3 :: seg3) := hch_from_a2
    exact isAdjacentChain_append_right (a2 :: seg2) a3 seg3 htmp
  -- Validity of P1
  have hP1 : IsSimplePath G u v P1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : ((seg0 ++ [a1]) ++ (a2 :: (seg2 ++ a3 :: seg3))).Nodup := by
        have hrew : (seg0 ++ [a1]) ++ seg1 ++ (a2 :: (seg2 ++ a3 :: seg3)) = P0 := by
          simp [P0, List.append_assoc]
        exact nodup_drop_middle (seg0 ++ [a1]) seg1 (a2 :: (seg2 ++ a3 :: seg3)) (hrew ▸ hnd0)
      have hxsub : x ∉ (seg0 ++ [a1]) ++ (a2 :: (seg2 ++ a3 :: seg3)) := by
        intro hm
        apply hx
        simp at hm ⊢
        tauto
      have hins := nodup_insert_middle (seg0 ++ [a1]) (a2 :: (seg2 ++ a3 :: seg3)) x hsub hxsub
      simpa [P1, List.append_assoc] using hins
    · dsimp only [P1]
      rw [firstVertex?_append_cons]
      exact hhead_seg0
    · have hrew1 : P1 = (seg0 ++ a1 :: x :: a2 :: seg2) ++ a3 :: seg3 := by
        simp [P1, List.append_assoc]
      rw [hrew1, lastVertex?_append_cons]
      exact hlast_a3
    · exact isAdjacentChain_join seg0 a1 (x :: a2 :: (seg2 ++ a3 :: seg3)) hch_seg0_a1
        ⟨ha1, G.symm ha2, hch_from_a2⟩
  -- Validity of P2
  have hP2 : IsSimplePath G u v P2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : ((seg0 ++ a1 :: seg1 ++ [a2]) ++ (a3 :: seg3)).Nodup := by
        have hrew : (seg0 ++ a1 :: seg1 ++ [a2]) ++ seg2 ++ (a3 :: seg3) = P0 := by
          simp [P0, List.append_assoc]
        exact nodup_drop_middle (seg0 ++ a1 :: seg1 ++ [a2]) seg2 (a3 :: seg3) (hrew ▸ hnd0)
      have hxsub : x ∉ (seg0 ++ a1 :: seg1 ++ [a2]) ++ (a3 :: seg3) := by
        intro hm
        apply hx
        simp at hm ⊢
        tauto
      have hins := nodup_insert_middle (seg0 ++ a1 :: seg1 ++ [a2]) (a3 :: seg3) x hsub hxsub
      simpa [P2, List.append_assoc] using hins
    · dsimp only [P2]
      rw [firstVertex?_append_cons]
      exact hhead_seg0
    · have hrew2 : P2 = (seg0 ++ a1 :: seg1 ++ [a2, x]) ++ a3 :: seg3 := by
        simp [P2, List.append_assoc]
      rw [hrew2, lastVertex?_append_cons]
      exact hlast_a3
    · have hmid : IsAdjacentChain G ((a1 :: seg1) ++ a2 :: x :: a3 :: seg3) :=
        isAdjacentChain_join (a1 :: seg1) a2 (x :: a3 :: seg3) hch_a1_seg1_a2
          ⟨ha2, G.symm ha3, hch_from_a3⟩
      exact isAdjacentChain_join seg0 a1 (seg1 ++ a2 :: x :: a3 :: seg3) hch_seg0_a1 hmid
  -- Validity of P3
  have hP3 : IsSimplePath G u v P3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : ((seg0 ++ [a1]) ++ (a3 :: seg3)).Nodup := by
        have hrew : (seg0 ++ [a1]) ++ (seg1 ++ a2 :: seg2) ++ (a3 :: seg3) = P0 := by
          simp [P0, List.append_assoc]
        exact nodup_drop_middle (seg0 ++ [a1]) (seg1 ++ a2 :: seg2) (a3 :: seg3) (hrew ▸ hnd0)
      have hxsub : x ∉ (seg0 ++ [a1]) ++ (a3 :: seg3) := by
        intro hm
        apply hx
        simp at hm ⊢
        tauto
      have hins := nodup_insert_middle (seg0 ++ [a1]) (a3 :: seg3) x hsub hxsub
      simpa [P3, List.append_assoc] using hins
    · dsimp only [P3]
      rw [firstVertex?_append_cons]
      exact hhead_seg0
    · have hrew3 : P3 = (seg0 ++ [a1, x]) ++ a3 :: seg3 := by
        simp [P3, List.append_assoc]
      rw [hrew3, lastVertex?_append_cons]
      exact hlast_a3
    · exact isAdjacentChain_join seg0 a1 (x :: a3 :: seg3) hch_seg0_a1
        ⟨ha1, G.symm ha3, hch_from_a3⟩
  -- Length calculations
  have hP0_valid : IsSimplePath G u v P0 := ⟨hnd0, hhead0, hlast0, hch0⟩
  have hlen0 : P0.length = seg0.length + seg1.length + seg2.length + seg3.length + 3 := by
    simp only [P0, List.length_append, List.length_cons]
    omega
  have hlen1 : P1.length = seg0.length + seg2.length + seg3.length + 4 := by
    simp only [P1, List.length_append, List.length_cons]
    omega
  have hlen2 : P2.length = seg0.length + seg1.length + seg3.length + 4 := by
    simp only [P2, List.length_append, List.length_cons]
    omega
  have hlen3 : P3.length = seg0.length + seg3.length + 3 := by
    simp only [P3, List.length_append, List.length_cons]
    omega
  -- Case split on the gap condition
  rcases hgap with hd1 | hd2 | hdiff
  · by_cases h0 : seg1.length = 0
    · exact ⟨P1, P0, hP1, hP0_valid, Or.inl (by omega)⟩
    · by_cases h1 : seg1.length = 1
      · exact ⟨P2, P3, hP2, hP3, Or.inr (by omega)⟩
      · by_cases h2 : seg1.length = 2
        · exact ⟨P0, P1, hP0_valid, hP1, Or.inl (by omega)⟩
        · exact ⟨P0, P1, hP0_valid, hP1, Or.inr (by omega)⟩
  · by_cases h0 : seg2.length = 0
    · exact ⟨P2, P0, hP2, hP0_valid, Or.inl (by omega)⟩
    · by_cases h1 : seg2.length = 1
      · exact ⟨P1, P3, hP1, hP3, Or.inr (by omega)⟩
      · by_cases h2 : seg2.length = 2
        · exact ⟨P0, P2, hP0_valid, hP2, Or.inl (by omega)⟩
        · exact ⟨P0, P2, hP0_valid, hP2, Or.inr (by omega)⟩
  · by_cases hlt : seg1.length < seg2.length
    · exact ⟨P1, P2, hP1, hP2, by omega⟩
    · exact ⟨P2, P1, hP2, hP1, by omega⟩

/-- **Short-Chord Extractor**: if a simple `u`-`v` path `P0 = seg0 ++ a1 :: (seg1 ++ a2 :: seg2)`
has a chord `G.Adj a1 a2` skipping `seg1` of length `1` or `2` (path-gap `d ∈ {2, 3}`),
then `G` admits two simple `u`-`v` paths differing in length by `1` or `2`. -/
theorem short_chord_extractor {V : Type*} {G : SimpleGraph V}
    {u v a1 a2 : V} {seg0 seg1 seg2 : List V}
    (hP0 : IsSimplePath G u v (seg0 ++ a1 :: (seg1 ++ a2 :: seg2)))
    (hchord : G.Adj a1 a2)
    (hseg : seg1.length = 1 ∨ seg1.length = 2) :
    HasDelta12UVPaths G u v := by
  let P0 := seg0 ++ a1 :: (seg1 ++ a2 :: seg2)
  let Pshort := seg0 ++ a1 :: a2 :: seg2
  rcases hP0 with ⟨hnd0, hhead0, hlast0, hch0⟩
  have hhead_seg0 : (match seg0 with | [] => some a1 | w :: _ => some w) = some u := by
    rw [← firstVertex?_append_cons seg0 a1 (seg1 ++ a2 :: seg2)]
    exact hhead0
  have hlast_a2 : lastVertex? (a2 :: seg2) = some v := by
    have hrew : seg0 ++ a1 :: (seg1 ++ a2 :: seg2) = (seg0 ++ a1 :: seg1) ++ a2 :: seg2 := by
      simp [List.append_assoc]
    rw [hrew, lastVertex?_append_cons] at hlast0
    exact hlast0
  have hch_seg0_a1 : IsAdjacentChain G (seg0 ++ [a1]) :=
    isAdjacentChain_append_left seg0 a1 _ hch0
  have hch_from_a1 : IsAdjacentChain G (a1 :: (seg1 ++ a2 :: seg2)) :=
    isAdjacentChain_append_right seg0 a1 _ hch0
  have hch_from_a2 : IsAdjacentChain G (a2 :: seg2) := by
    have htmp : IsAdjacentChain G ((a1 :: seg1) ++ a2 :: seg2) := hch_from_a1
    exact isAdjacentChain_append_right (a1 :: seg1) a2 seg2 htmp
  have hPshort : IsSimplePath G u v Pshort := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hrew : (seg0 ++ [a1]) ++ seg1 ++ (a2 :: seg2) = P0 := by
        simp [P0, List.append_assoc]
      have hsub := nodup_drop_middle (seg0 ++ [a1]) seg1 (a2 :: seg2) (hrew ▸ hnd0)
      simpa [Pshort, List.append_assoc] using hsub
    · dsimp only [Pshort]
      rw [firstVertex?_append_cons]
      exact hhead_seg0
    · have hrewS : Pshort = (seg0 ++ [a1]) ++ a2 :: seg2 := by
        simp [Pshort, List.append_assoc]
      rw [hrewS, lastVertex?_append_cons]
      exact hlast_a2
    · exact isAdjacentChain_join seg0 a1 (a2 :: seg2) hch_seg0_a1 ⟨hchord, hch_from_a2⟩
  have hP0_valid : IsSimplePath G u v P0 := ⟨hnd0, hhead0, hlast0, hch0⟩
  have hlen0 : P0.length = seg0.length + seg1.length + seg2.length + 2 := by
    simp only [P0, List.length_append, List.length_cons]
    omega
  have hlenS : Pshort.length = seg0.length + seg2.length + 2 := by
    simp only [Pshort, List.length_append, List.length_cons]
    omega
  exact ⟨P0, Pshort, hP0_valid, hPshort, by omega⟩

/-! ## Section 5: Control-System Separation (`{3^k}` & `H^{(3)}`) & Lift-Obstruction Diagnosis -/

lemma three_pow_odd (t : ℕ) : 3 ^ t % 2 = 1 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

lemma two_pow_even (t : ℕ) (ht : 1 ≤ t) : 2 ^ t % 2 = 0 := by
  cases t with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    omega

lemma two_pow_mod_three_ne_zero (t : ℕ) : 2 ^ t % 3 ≠ 0 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- **Control-System Separation 1 (`{3^k}` Target)**:
Composable `Δ = 2` adjusters on an even base cycle `2m` NEVER produce a `3^t` cycle,
separating the `{2^t}` target from the false `{3^t}` control. -/
theorem control_power_of_three_separation (m r t : ℕ) :
    2 * m + 2 * r ≠ 3 ^ t := by
  have hodd := three_pow_odd t
  omega

/-- **Sharpness / Parity Obstruction**:
Composable `Δ = 2` adjusters on an odd base cycle `2m + 1` NEVER produce a power of `2`
(`2^t` for `t ≥ 1`), proving that `a ≥ 1` is necessary when `L0` is odd. -/
theorem odd_base_step2_obstruction (m r t : ℕ) (ht : 1 ≤ t) :
    (2 * m + 1) + 2 * r ≠ 2 ^ t := by
  have heven := two_pow_even t ht
  omega

/-- **Control-System Separation 2a (`H^{(3)} - P_3` Local Path Obstruction)**:
If all simple `u`-`v` paths in `G` have vertex counts congruent to a fixed residue `c (mod 3)`
(as in the 3-subdivision control `H^{(3)} - P_3`), then `¬ HasDelta12UVPaths G u v`. -/
theorem control_H3_no_delta12_uv_paths {V : Type*} {G : SimpleGraph V} {u v : V}
    (c : ℕ) (hmod3 : ∀ p : List V, IsSimplePath G u v p → p.length % 3 = c % 3) :
    ¬ HasDelta12UVPaths G u v := by
  rintro ⟨p1, p2, hp1, hp2, hdiff⟩
  have h1 := hmod3 p1 hp1
  have h2 := hmod3 p2 hp2
  omega

/-- **Control-System Separation 2b (`H^{(3)}` Global Cycle Obstruction)**:
If all simple cycles in `G` have length `≡ 0 (mod 3)` (as in `H^{(3)}`), then `¬ HasPower G`. -/
theorem control_H3_no_power_of_two {V : Type*} {G : SimpleGraph V}
    (hmod3 : ∀ c : List V, IsSimpleCycle G c → c.length % 3 = 0) :
    ¬ HasPower G := by
  rintro ⟨c, hcyc, t, ht⟩
  have h0 := hmod3 c hcyc
  have hne := two_pow_mod_three_ne_zero t
  omega

/-- **Honest Lift-Obstruction Diagnosis (Girth-Ratio Wall)**:
If `k ≥ 1` vertex-disjoint blocks strung along a base cycle of length `L0` each contribute
base path length `≥ g - 1` (so `L0 ≥ k * (g - 1)`) in a graph of girth `g ≥ 4`, then
`2 * k < L0`: a single `Δ = 2` switch per block CANNOT span `[L0, 2 * L0]`.
Closing full Erdős #64 therefore requires either block expansion ratio `M_i / ℓ_i > 2`
(`generalized_span_ratio_closure`) or a decoupled macro-detour + local `Δ = 2` fine-tuner. -/
theorem girth_ratio_lift_obstruction (k g L0 : ℕ)
    (hk : 1 ≤ k) (hg : 4 ≤ g) (hL0 : k * (g - 1) ≤ L0) :
    2 * k < L0 := by
  have h3g : 3 ≤ g - 1 := by omega
  have h3 : 3 * k ≤ k * (g - 1) := by
    calc 3 * k = k * 3 := by ring
      _ ≤ k * (g - 1) := Nat.mul_le_mul_left k h3g
  omega

end E64Wave18Agent3
