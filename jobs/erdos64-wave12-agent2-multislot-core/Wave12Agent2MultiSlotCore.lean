import Mathlib

/-!
# Erdős Problem #64 — Wave 12 Agent 2: Generalized Multi-Branch Stride-2^r Dyadic-Hitting
# & Global Structural Existence Theorems for `EGRob3ConnCoreSharp`

Zero-drift formalization building directly on Wave 11 Agent 2's GREEN Lean 4.36.0 foundation
(`Wave11Agent2EGRobCore.lean`, commit `cb05cb28c1c99a6e41ba744f3cbe14d0ceeb20db`).
No Cayley/group/symmetry assumptions, no `δ ≥ 4`, no `C_k`-factor assumptions, no growing girth,
and no bounded-order 2-port gadget catalogs. Standard axioms only; fully machine-checked in Lean 4.36.0.
-/

namespace E64Wave12Agent2

open Finset SimpleGraph

/-! ### Section 1: Core Definitions & Foundation Helpers -/

def IsPow2Ge4 (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ IsPow2Ge4 p.length

def CutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2

def IsKEdgeConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ (CutEdges G S).card

def IsCubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 3

def IsNear2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 ∧
    ∀ w : V, w ≠ u → w ≠ v → G.degree w = 3

lemma nat_dvd_sub_local {s a b : ℕ} (ha : s ∣ a) (hb : s ∣ b) : s ∣ a - b := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨ka - kb, by rw [Nat.mul_sub_left_distrib]⟩

lemma eq_of_walk_length_zero_local {V : Type*} {G : SimpleGraph V} {a b : V}
    (r : G.Walk a b) (h : r.length = 0) : a = b := by
  cases r with
  | nil => rfl
  | cons _ _ => simp at h

lemma cubic_deleteEdge_isNear2_local {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : IsCubic H) {u v : V} (huv : H.Adj u v) :
    IsNear2 (H.deleteEdges {s(u, v)}) u v := by
  classical
  have hne : u ≠ v := H.ne_of_adj huv
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · simp [SimpleGraph.deleteEdges_adj]
  · have hnf : (H.deleteEdges {s(u, v)}).neighborFinset u = (H.neighborFinset u).erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hneq⟩
        exact ⟨fun hw => hneq (Or.inl ⟨trivial, hw⟩), hadj⟩
      · rintro ⟨hw, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hw rfl
        · exact hne h1
    rw [SimpleGraph.degree, hnf,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H u v).mpr huv)]
    have := hH u
    rw [SimpleGraph.degree] at this
    omega
  · have hnf : (H.deleteEdges {s(u, v)}).neighborFinset v = (H.neighborFinset v).erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hneq⟩
        exact ⟨fun hw => hneq (Or.inr ⟨trivial, hw⟩), hadj⟩
      · rintro ⟨hw, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact hne h1.symm
        · exact hw rfl
    rw [SimpleGraph.degree, hnf,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H v u).mpr huv.symm)]
    have := hH v
    rw [SimpleGraph.degree] at this
    omega
  · intro w hwu hwv
    have hnf : (H.deleteEdges {s(u, v)}).neighborFinset w = H.neighborFinset w := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff]
      constructor
      · exact fun h => h.1
      · intro hadj
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hwu h1
        · exact hwv h1
    rw [SimpleGraph.degree, hnf]
    exact hH w

lemma cutEdges_deleteEdge_card_eq_same_side_local {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (S : Finset V) (hsame : u ∈ S ↔ v ∈ S) :
    (CutEdges (H.deleteEdges {s(u, v)}) S).card = (CutEdges H S).card := by
  classical
  congr 1
  ext ⟨a, b⟩
  simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, hadj, _⟩
    exact ⟨hab, hadj⟩
  · rintro ⟨⟨ha, hb⟩, hadj⟩
    refine ⟨⟨ha, hb⟩, hadj, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hb (hsame.mp ha)
    · exact hb (hsame.mpr ha)

/-! ### Section 2: Unified Stride-2^r Dyadic-Octave Forcing -/

/-- Sharp Stride-2^r Dyadic-Octave Forcing (`r ≥ 1`):
    Any interval `[a, b]` with `4 ≤ a ≤ b`, `2^r ∣ a`, and `2 * a ≤ b + 2^(r+1)`
    contains a power of 2 `L = 2^k ≥ 4` divisible by `2^r`. -/
theorem exists_pow2_in_stride_dyadic_interval {r a b : ℕ}
    (hr : 1 ≤ r) (ha4 : 4 ≤ a) (hab : a ≤ b)
    (hdvd : 2 ^ r ∣ a) (hspan : 2 * a ≤ b + 2 ^ (r + 1)) :
    ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ 2 ^ r ∣ L ∧ IsPow2Ge4 L := by
  by_cases hpow : ∃ k : ℕ, 2 ≤ k ∧ a = 2 ^ k
  · rcases hpow with ⟨k, hk, rfl⟩
    exact ⟨2 ^ k, le_rfl, hab, hdvd, ⟨k, hk, rfl⟩⟩
  · rcases hdvd with ⟨q, hq⟩
    have hq1 : q ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hq
      have hr2 : 2 ≤ r := by
        by_contra hlt
        have hr1 : r = 1 := by omega
        subst hr1
        omega
      exact hpow ⟨r, hr2, hq⟩
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2, ← pow_succ] at hq
      exact hpow ⟨r + 1, by omega, hq⟩
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      omega
    have hq3 : 3 ≤ q := by omega
    have ha_ge3 : 3 * 2 ^ r ≤ a := by
      rw [hq]
      nlinarith
    have hpow_r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    have ha_sub_ge : 2 ^ (r + 1) ≤ a - 1 := by omega
    have hne : a - 1 ≠ 0 := by omega
    set m := Nat.log 2 (a - 1)
    have hm_ge : r + 1 ≤ m := Nat.le_log_of_pow_le (by norm_num) ha_sub_ge
    have hlog_le : 2 ^ m ≤ a - 1 := Nat.pow_log_le_self 2 hne
    have hlt_pow : a - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (a - 1)
    have hdvd_m : 2 ^ r ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd_m with ⟨c, hc⟩
    have hc_lt : c < q := by
      by_contra hge
      push Not at hge
      have : a ≤ 2 ^ m := by
        rw [hq, hc]
        exact Nat.mul_le_mul_left (2 ^ r) hge
      omega
    have hstrict : 2 ^ m ≤ a - 2 ^ r := by
      have h1 : 2 ^ m + 2 ^ r ≤ a := by
        rw [hc, hq]
        have : 2 ^ r * c + 2 ^ r = 2 ^ r * (c + 1) := by ring
        rw [this]
        exact Nat.mul_le_mul_left (2 ^ r) (by omega)
      omega
    have hpow_le : 2 ^ (m + 1) ≤ b := by
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      omega
    have hdvd_m1 : 2 ^ r ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact ⟨2 ^ (m + 1), by omega, hpow_le, hdvd_m1, ⟨m + 1, by omega, rfl⟩⟩

/-- Unified Stride-2^r Dyadic-Octave Forcing for all `r ≥ 0` (subsumes Wave 11 `r = 0, 1`). -/
theorem exists_pow2_in_dyadic_interval_all_r {r a b : ℕ}
    (hb4 : 4 ≤ b) (hab : a ≤ b)
    (hmin_r : 1 ≤ r → 4 ≤ a)
    (hdvd : 2 ^ r ∣ a) (hspan : 2 * a ≤ b + 2 ^ (r + 1)) :
    ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ 2 ^ r ∣ L ∧ IsPow2Ge4 L := by
  by_cases hr0 : r = 0
  · subst hr0
    by_cases ha4 : a ≤ 4
    · exact ⟨4, ha4, hb4, one_dvd 4, ⟨2, le_rfl, rfl⟩⟩
    · have hne : a - 1 ≠ 0 := by omega
      set k := Nat.log 2 (a - 1) + 1
      have hlog_le : 2 ^ Nat.log 2 (a - 1) ≤ a - 1 := Nat.pow_log_le_self 2 hne
      have hlt_pow : a - 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (a - 1)
      have hk2 : 2 ≤ k := by
        have h2le : 2 ≤ Nat.log 2 (a - 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
        omega
      have hpow_le : 2 ^ k ≤ 2 * (a - 1) := by
        rw [show k = Nat.log 2 (a - 1) + 1 from rfl, pow_succ]
        omega
      exact ⟨2 ^ k, by omega, by omega, one_dvd _, ⟨k, hk2, rfl⟩⟩
  · have hr1 : 1 ≤ r := by omega
    exact exists_pow2_in_stride_dyadic_interval hr1 (hmin_r hr1) hab hdvd hspan

/-! ### Section 3: Generalized Multi-Branch Gap-Bounded Minkowski Sumset Theory -/

/-- Minkowski sumset membership for a list of shift-lists `Ls : List (List ℕ)`. -/
def MinkowskiSumOf : List (List ℕ) → ℕ → Prop
  | [], t => t = 0
  | A :: rest, t => ∃ a ∈ A, a ≤ t ∧ MinkowskiSumOf rest (t - a)

/-- Maximum element of a list of natural numbers (0 for empty list). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (listMax l)

/-- Total span of a list of multi-branch shift-lists. -/
def totalSpan (Ls : List (List ℕ)) : ℕ :=
  (Ls.map listMax).sum

/-- A shift-list `A` is `(s, M)`-stride-gap-bounded if `0 ∈ A`, `listMax A ∈ A`,
    every element of `A` is divisible by `s`, and every `s`-multiple `t ≤ listMax A`
    is within distance `M` above some `a ∈ A`. -/
def StrideGapBounded (s M : ℕ) (A : List ℕ) : Prop :=
  0 ∈ A ∧ listMax A ∈ A ∧ (∀ a ∈ A, s ∣ a) ∧
    ∀ t : ℕ, s ∣ t → t ≤ listMax A → ∃ a ∈ A, a ≤ t ∧ t ≤ a + M

/-- Consecutive-gap predicate on a sorted list `A` of multiples of `s`:
    adjacent differences are bounded by `s + M`. -/
def ConsecGapsLe (gap : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ b - a ≤ gap ∧ ConsecGapsLe gap (b :: rest)

lemma consecGaps_cover_aux {s M : ℕ} {x : ℕ} {xs : List ℕ}
    (hx_dvd : s ∣ x) (hxs_dvd : ∀ a ∈ xs, s ∣ a)
    (hgaps : ConsecGapsLe (s + M) (x :: xs))
    (t : ℕ) (ht_dvd : s ∣ t) (hx_le : x ≤ t) (ht_le : t ≤ listMax (x :: xs)) :
    ∃ a ∈ (x :: xs), a ≤ t ∧ t ≤ a + M := by
  induction xs generalizing x with
  | nil =>
    simp only [listMax, Nat.max_zero] at ht_le
    exact ⟨x, List.mem_cons_self .., hx_le, by omega⟩
  | cons y ys ih =>
    rcases hgaps with ⟨hxy, hdiff, hrest⟩
    have hy_dvd : s ∣ y := hxs_dvd y (List.mem_cons_self ..)
    have hys_dvd : ∀ a ∈ ys, s ∣ a := fun a ha => hxs_dvd a (List.mem_cons_of_mem y ha)
    by_cases hty : t < y
    · rcases ht_dvd with ⟨qt, hqt⟩
      rcases hy_dvd with ⟨qy, hqy⟩
      have hqlt : qt + 1 ≤ qy := by
        by_contra hge
        push Not at hge
        have : y ≤ t := by
          rw [hqy, hqt]
          exact Nat.mul_le_mul_left s (by omega)
        omega
      have hts : t + s ≤ y := by
        rw [hqt, hqy]
        have : s * qt + s = s * (qt + 1) := by ring
        rw [this]
        exact Nat.mul_le_mul_left s hqlt
      exact ⟨x, List.mem_cons_self .., hx_le, by omega⟩
    · have hyt : y ≤ t := by omega
      have hmax_eq : listMax (x :: y :: ys) = listMax (y :: ys) := by
        simp only [listMax]
        have hy_le_max : y ≤ max y (listMax ys) := le_max_left _ _
        exact max_eq_right (le_trans hxy hy_le_max)
      rw [hmax_eq] at ht_le
      rcases ih hy_dvd hys_dvd hrest hyt ht_le with ⟨a, ha, h1, h2⟩
      exact ⟨a, List.mem_cons_of_mem x ha, h1, h2⟩

/-- Concrete consecutive-gap criterion: any sorted list `0 :: xs` of `s`-multiples
    with consecutive gaps `≤ s + M` and `listMax (0 :: xs) ∈ (0 :: xs)` is `StrideGapBounded s M`. -/
theorem strideGapBounded_of_sorted_gaps {s M : ℕ} {xs : List ℕ}
    (hdvd : ∀ a ∈ (0 :: xs), s ∣ a)
    (hmax_mem : listMax (0 :: xs) ∈ (0 :: xs))
    (hgaps : ConsecGapsLe (s + M) (0 :: xs)) :
    StrideGapBounded s M (0 :: xs) := by
  refine ⟨List.mem_cons_self .., hmax_mem, hdvd, ?_⟩
  intro t ht_dvd ht_le
  exact consecGaps_cover_aux (dvd_zero s)
    (fun a ha => hdvd a (List.mem_cons_of_mem 0 ha)) hgaps t ht_dvd (Nat.zero_le t) ht_le

/-- Generalized Multi-Branch Brown Completeness (`MultiStepComplete s`):
    Each slot `A` has `StrideGapBounded s (totalSpan rest) A`. -/
def MultiStepComplete (s : ℕ) : List (List ℕ) → Prop
  | [] => True
  | A :: rest => MultiStepComplete s rest ∧ StrideGapBounded s (totalSpan rest) A

/-- Generalized Multi-Branch Gap-Bounded Minkowski Sumset Theorem:
    If `MultiStepComplete s Ls`, then `MinkowskiSumOf Ls` covers EVERY multiple of `s`
    in `[0, totalSpan Ls]`. -/
theorem multi_step_complete_minkowski (s : ℕ) (Ls : List (List ℕ))
    (hM : MultiStepComplete s Ls) :
    ∀ t : ℕ, s ∣ t → t ≤ totalSpan Ls → MinkowskiSumOf Ls t := by
  induction Ls with
  | nil =>
    intro t _ ht
    simp only [totalSpan, List.map_nil, List.sum_nil] at ht
    exact Nat.eq_zero_of_le_zero ht
  | cons A rest ih =>
    rcases hM with ⟨hrest, _, hmaxmem, hdvdA, hgapA⟩
    intro t ht_dvd ht_le
    have hspan_cons : totalSpan (A :: rest) = listMax A + totalSpan rest := by
      simp [totalSpan]
    rw [hspan_cons] at ht_le
    by_cases hleW : t ≤ listMax A
    · rcases hgapA t ht_dvd hleW with ⟨a, ha_mem, ha_le, ht_le_a⟩
      have hsub_dvd : s ∣ t - a := nat_dvd_sub_local ht_dvd (hdvdA a ha_mem)
      exact ⟨a, ha_mem, ha_le, ih hrest (t - a) hsub_dvd (by omega)⟩
    · have hW_le : listMax A ≤ t := by omega
      have hsub_dvd : s ∣ t - listMax A := nat_dvd_sub_local ht_dvd (hdvdA (listMax A) hmaxmem)
      exact ⟨listMax A, hmaxmem, hW_le, ih hrest (t - listMax A) hsub_dvd (by omega)⟩

/-- Wave 11's `StepComplete s` on binary shift lists embeds strictly into `MultiStepComplete s`. -/
def StepCompleteBin (s : ℕ) : List ℕ → Prop
  | [] => True
  | d :: rest => StepCompleteBin s rest ∧ d ≤ s + rest.sum

lemma totalSpan_map_pair (rest : List ℕ) :
    totalSpan (rest.map fun x => [0, x]) = rest.sum := by
  induction rest with
  | nil => rfl
  | cons x xs ihx =>
    simp only [totalSpan, List.map_cons, List.sum_cons, listMax] at ihx ⊢
    omega

theorem binary_stepComplete_implies_multiStepComplete (s : ℕ) (ds : List ℕ)
    (hdvd : ∀ d ∈ ds, s ∣ d) (hB : StepCompleteBin s ds) :
    MultiStepComplete s (ds.map fun d => [0, d]) := by
  induction ds with
  | nil => trivial
  | cons d rest ih =>
    rcases hB with ⟨hrestB, hd_le⟩
    have hrest_dvd : ∀ x ∈ rest, s ∣ x := fun x hx => hdvd x (List.mem_cons_of_mem d hx)
    refine ⟨ih hrest_dvd hrestB, ?_⟩
    rw [totalSpan_map_pair]
    have hmax_eq : listMax [0, d] = d := by simp [listMax]
    refine ⟨List.mem_cons_self .., by rw [hmax_eq]; simp, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h0 | hd_eq
      · rw [h0]; exact dvd_zero s
      · rw [hd_eq]; exact hdvd d (List.mem_cons_self ..)
    · intro t ht_dvd ht_le
      rw [hmax_eq] at ht_le
      by_cases htd : t = d
      · exact ⟨d, by simp, by omega, by omega⟩
      · have ht_lt : t < d := by omega
        rcases ht_dvd with ⟨qt, hqt⟩
        rcases hdvd d (List.mem_cons_self ..) with ⟨qd, hqd⟩
        have hqlt : qt + 1 ≤ qd := by
          by_contra hge
          push Not at hge
          have : d ≤ t := by
            rw [hqd, hqt]
            exact Nat.mul_le_mul_left s (by omega)
          omega
        have hts : t + s ≤ d := by
          rw [hqt, hqd]
          have : s * qt + s = s * (qt + 1) := by ring
          rw [this]
          exact Nat.mul_le_mul_left s hqlt
        exact ⟨0, List.mem_cons_self .., Nat.zero_le t, by omega⟩

/-- Per-slot Residue-Adjuster Alignment:
    `ResidueAligned Ls cs Bs` means each slot `A_i` in `Ls` contains `c_i + b` for every `b ∈ B_i`. -/
def ResidueAligned : List (List ℕ) → List ℕ → List (List ℕ) → Prop
  | [], [], [] => True
  | A :: Ls, c :: cs, B :: Bs =>
      (∀ b ∈ B, c + b ∈ A) ∧ ResidueAligned Ls cs Bs
  | _, _, _ => False

lemma minkowski_of_residueAligned {Ls Bs : List (List ℕ)} {cs : List ℕ}
    (hal : ResidueAligned Ls cs Bs) {t : ℕ} (ht : MinkowskiSumOf Bs t) :
    MinkowskiSumOf Ls (cs.sum + t) := by
  induction Ls generalizing cs Bs t with
  | nil =>
    cases cs with
    | nil =>
      cases Bs with
      | nil =>
        simp only [MinkowskiSumOf] at ht
        subst ht
        simp [MinkowskiSumOf]
      | cons _ _ => cases hal
    | cons _ _ => cases hal
  | cons A Ls ih =>
    cases cs with
    | nil => cases hal
    | cons c cs =>
      cases Bs with
      | nil => cases hal
      | cons B Bs =>
        rcases hal with ⟨hsub, hrest⟩
        rcases ht with ⟨b, hbB, hble, ht_rest⟩
        refine ⟨c + b, hsub b hbB, ?_, ?_⟩
        · simp only [List.sum_cons]; omega
        · have heq : (c :: cs).sum + t - (c + b) = cs.sum + (t - b) := by
            simp only [List.sum_cons]; omega
          rw [heq]
          exact ih hrest ht_rest

/-- Constructive Residue-Adjuster + `MultiStepComplete s` Theorem:
    If `Ls` admits per-slot offsets `cs` and stride-`s` sub-slots `Bs` that are `MultiStepComplete s`,
    then `MinkowskiSumOf Ls` covers EVERY `cs.sum + t` with `s ∣ t` and `t ≤ totalSpan Bs`. -/
theorem minkowski_shifted_residue_adjuster {s : ℕ} {Ls Bs : List (List ℕ)} {cs : List ℕ}
    (hal : ResidueAligned Ls cs Bs) (hM : MultiStepComplete s Bs) :
    ∀ t : ℕ, s ∣ t → t ≤ totalSpan Bs → MinkowskiSumOf Ls (cs.sum + t) :=
  fun t hdvd hle => minkowski_of_residueAligned hal (multi_step_complete_minkowski s Bs hM t hdvd hle)

/-- Arithmetic Master Theorem: Residue-Adjuster + `MultiStepComplete (2^r)` forces a `2^k ≥ 4`. -/
theorem multi_stride_dyadic_octave_forcing {r : ℕ} {Ls Bs : List (List ℕ)} {cs : List ℕ}
    (hr : 1 ≤ r)
    (hal : ResidueAligned Ls cs Bs)
    (hM : MultiStepComplete (2 ^ r) Bs)
    (ha4 : 4 ≤ cs.sum)
    (hdvd : 2 ^ r ∣ cs.sum)
    (hspan : cs.sum ≤ totalSpan Bs + 2 ^ (r + 1)) :
    ∃ L : ℕ, MinkowskiSumOf Ls L ∧ IsPow2Ge4 L := by
  have hdyad := exists_pow2_in_stride_dyadic_interval hr ha4
    (Nat.le_add_right cs.sum (totalSpan Bs)) hdvd (by omega)
  rcases hdyad with ⟨L, hlo, hhi, hLdvd, hpow⟩
  have htdvd : 2 ^ r ∣ L - cs.sum := nat_dvd_sub_local hLdvd hdvd
  have hmem := minkowski_shifted_residue_adjuster hal hM (L - cs.sum) htdvd (by omega)
  have heq : cs.sum + (L - cs.sum) = L := by omega
  rw [heq] at hmem
  exact ⟨L, hmem, hpow⟩

/-! ### Section 4: Graph-Level `MultiSlotChain` Engine & Master Closure Gates -/

lemma getElem_edges_local {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi : i < p.edges.length) :
    p.edges[i]'hi = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj rest ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
      exact ih (by simpa using hi)

/-- A closed walk of length `≥ 3` with `p.support.tail.Nodup` is a genuine simple cycle. -/
theorem isCycle_of_support_tail_nodup {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) :
    p.IsCycle := by
  have hne : p ≠ SimpleGraph.Walk.nil := by
    intro h
    subst h
    simp at hlen
  have htrail : p.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, List.nodup_iff_injective_get]
    intro i j hij
    by_contra hneq
    have hcases : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hneq (Fin.ext h)
      omega
    have hcore : ∀ (i j : Fin p.edges.length), i.val < j.val → p.edges.get i = p.edges.get j → False := by
      intro i j hlt hij
      have hi_len : i.val < p.length := by simpa [SimpleGraph.Walk.length_edges] using i.isLt
      have hj_len : j.val < p.length := by simpa [SimpleGraph.Walk.length_edges] using j.isLt
      have he_i : p.edges.get i = s(p.getVert i.val, p.getVert (i.val + 1)) := by
        simpa using getElem_edges_local p i.isLt
      have he_j : p.edges.get j = s(p.getVert j.val, p.getVert (j.val + 1)) := by
        simpa using getElem_edges_local p j.isLt
      rw [he_i, he_j, Sym2.eq_iff] at hij
      have htail_inj : ∀ a b : ℕ, a < p.length → b < p.length →
          p.getVert (a + 1) = p.getVert (b + 1) → a = b := by
        intro a b ha hb heq
        have hlen_tail : p.support.tail.length = p.length := by
          simp [SimpleGraph.Walk.length_support]
        have ha' : a < p.support.tail.length := by omega
        have hb' : b < p.support.tail.length := by omega
        have hga : p.support.tail[a]'ha' = p.getVert (a + 1) := by
          rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
        have hgb : p.support.tail[b]'hb' = p.getVert (b + 1) := by
          rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
        have hget : p.support.tail[a]'ha' = p.support.tail[b]'hb' := by
          rw [hga, hgb, heq]
        have hfin : (⟨a, ha'⟩ : Fin p.support.tail.length) = ⟨b, hb'⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) hget
        exact congrArg Fin.val hfin
      rcases hij with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have := htail_inj i.val j.val hi_len hj_len h2
        omega
      · by_cases hi0 : i.val = 0
        · have hv0 : p.getVert 0 = p.getVert p.length := by
            simp [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
          rw [hi0] at h1 h2
          rw [hv0] at h1
          have hjp : j.val + 1 = p.length := by
            have := htail_inj (p.length - 1) j.val (by omega) hj_len (by
              have : p.length - 1 + 1 = p.length := by omega
              rw [this]; exact h1)
            omega
          have hj1 : j.val = 1 := by
            have := htail_inj 0 (j.val - 1) (by omega) (by omega) (by
              have : j.val - 1 + 1 = j.val := by omega
              rw [this]; exact h2)
            omega
          omega
        · have hjm : j.val = i.val + 1 := by
            have := htail_inj i.val (j.val - 1) hi_len (by omega) (by
              have : j.val - 1 + 1 = j.val := by omega
              rw [this]; exact h2)
            omega
          have := htail_inj (i.val - 1) j.val (by omega) hj_len (by
            have : i.val - 1 + 1 = i.val := by omega
            rw [this]; exact h1)
          omega
    rcases hcases with hlt | hlt
    · exact hcore i j hlt hij
    · exact hcore j i hlt hij.symm
  exact SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk htrail hne) hnodup

/-- Inductive Multi-Branch Choice-Slot Chain from `u` to `v` in `G`.
    Each slot offers an arbitrary list of alternative walks `alts : List (G.Walk u w)`. -/
inductive MultiSlotChain {V : Type*} (G : SimpleGraph V) : V → V → Type _
  | nil (u : V) : MultiSlotChain G u u
  | cons {u w v : V} (alts : List (G.Walk u w)) (rest : MultiSlotChain G w v) :
      MultiSlotChain G u v

namespace MultiSlotChain

/-- All vertices appearing in `support.tail` of any alternative walk in any slot. -/
def tailVerts {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, MultiSlotChain G u v → List V
  | _, _, .nil _ => []
  | _, _, .cons alts rest => (alts.flatMap fun p => p.support.tail) ++ rest.tailVerts

/-- Disjointness invariant: every alternative walk in every slot has `support.tail.Nodup`
    and is completely disjoint from `rest.tailVerts`. -/
def IsDisjoint {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, MultiSlotChain G u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons alts rest =>
      (∀ p ∈ alts, p.support.tail.Nodup ∧ List.Disjoint p.support.tail rest.tailVerts) ∧
      rest.IsDisjoint

/-- The list of available walk-length lists for each slot. -/
def lenLists {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, MultiSlotChain G u v → List (List ℕ)
  | _, _, .nil _ => []
  | _, _, .cons alts rest => (alts.map SimpleGraph.Walk.length) :: rest.lenLists

/-- Every Minkowski sum `L` realizable by `c.lenLists` is realized by an actual walk
    `p : G.Walk u v` of length `L` with `p.support.tail.Nodup` and `p.support.tail ⊆ c.tailVerts`. -/
theorem exists_evalWalk_of_minkowskiSum {V : Type*} {G : SimpleGraph V}
    {u v : V} (c : MultiSlotChain G u v) (hD : c.IsDisjoint) {L : ℕ}
    (hL : MinkowskiSumOf c.lenLists L) :
    ∃ p : G.Walk u v, p.length = L ∧ p.support.tail.Nodup ∧
      ∀ x ∈ p.support.tail, x ∈ c.tailVerts := by
  induction c generalizing L with
  | nil u =>
    simp only [lenLists, MinkowskiSumOf] at hL
    subst hL
    exact ⟨SimpleGraph.Walk.nil, rfl, by simp, fun x hx => by simp at hx⟩
  | cons alts rest ih =>
    rcases hD with ⟨hal, hrestD⟩
    simp only [lenLists, MinkowskiSumOf] at hL
    rcases hL with ⟨a, ha_mem, ha_le, hrestL⟩
    rcases List.mem_map.mp ha_mem with ⟨p0, hp0_mem, rfl⟩
    rcases ih hrestD hrestL with ⟨p_rest, hlen_rest, hnodup_rest, hsub_rest⟩
    rcases hal p0 hp0_mem with ⟨hnodup0, hdisj0⟩
    refine ⟨p0.append p_rest, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, hlen_rest]
      omega
    · rw [SimpleGraph.Walk.support_append,
        List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
      refine List.nodup_append.mpr ⟨hnodup0, hnodup_rest, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact hdisj0 hx (hsub_rest x hy)
    · intro x hx
      rw [SimpleGraph.Walk.support_append,
        List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)] at hx
      simp only [tailVerts, List.mem_append, List.mem_flatMap] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inl ⟨p0, hp0_mem, h1⟩
      · exact Or.inr (hsub_rest x h2)

/-- Every realizable Minkowski sum `L ≥ 3` on a disjoint `MultiSlotChain` ring yields
    a genuine `SimpleGraph.Walk.IsCycle` of length `L`. -/
theorem exists_cycle_of_minkowskiSum {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : MultiSlotChain G v0 v0) (hD : ring.IsDisjoint) {L : ℕ}
    (hL : MinkowskiSumOf ring.lenLists L) (hlen : 3 ≤ L) :
    ∃ p : G.Walk v0 v0, p.IsCycle ∧ p.length = L := by
  rcases exists_evalWalk_of_minkowskiSum ring hD hL with ⟨p, hplen, hnodup, _⟩
  exact ⟨p, isCycle_of_support_tail_nodup p (by omega) hnodup, hplen⟩

/-- Master Stride-2^r Residue-Covering Gate (`ModDyadicCover r`, validated 42/42 on Near2):
    If a disjoint `MultiSlotChain` ring realizes every multiple of `2^r` in `[a, b]`
    meeting the sharp dyadic-octave bound `2 * a ≤ b + 2 ^ (r + 1)`, then `HasPow2Cycle G`. -/
theorem hasPow2Cycle_of_modDyadicCover {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : MultiSlotChain G v0 v0) (hD : ring.IsDisjoint)
    {r a b : ℕ} (hb4 : 4 ≤ b) (hab : a ≤ b)
    (hmin_r : 1 ≤ r → 4 ≤ a)
    (hdvd : 2 ^ r ∣ a) (hspan : 2 * a ≤ b + 2 ^ (r + 1))
    (hcov : ∀ L : ℕ, a ≤ L → L ≤ b → 2 ^ r ∣ L → MinkowskiSumOf ring.lenLists L) :
    HasPow2Cycle G := by
  rcases exists_pow2_in_dyadic_interval_all_r hb4 hab hmin_r hdvd hspan with
    ⟨L, hlo, hhi, hLdvd, hpow⟩
  have hL3 : 3 ≤ L := by
    rcases hpow with ⟨k, hk, rfl⟩
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  rcases exists_cycle_of_minkowskiSum ring hD (hcov L hlo hhi hLdvd) hL3 with
    ⟨p, hcyc, hplen⟩
  exact ⟨v0, p, hcyc, hplen.symm ▸ hpow⟩

/-- Constructive Residue-Adjuster + `MultiStepComplete (2^r)` Closure Gate (validated 42/42). -/
theorem hasPow2Cycle_of_residueAdjuster_multiStepComplete {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : MultiSlotChain G v0 v0) (hD : ring.IsDisjoint)
    {r : ℕ} (hr : 1 ≤ r) {cs : List ℕ} {Bs : List (List ℕ)}
    (hal : ResidueAligned ring.lenLists cs Bs)
    (hM : MultiStepComplete (2 ^ r) Bs)
    (ha4 : 4 ≤ cs.sum)
    (hdvd : 2 ^ r ∣ cs.sum) (hspan : cs.sum ≤ totalSpan Bs + 2 ^ (r + 1)) :
    HasPow2Cycle G := by
  rcases multi_stride_dyadic_octave_forcing hr hal hM ha4 hdvd hspan with ⟨L, hL, hpow⟩
  have hL3 : 3 ≤ L := by
    rcases hpow with ⟨k, hk, rfl⟩
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  rcases exists_cycle_of_minkowskiSum ring hD hL hL3 with ⟨p, hcyc, hplen⟩
  exact ⟨v0, p, hcyc, hplen.symm ▸ hpow⟩

/-- Direct `NoCubicHittingEdge3EC` / `EGRob3ConnCoreSharp` Master Closure Gate:
    If `H - e` admits a disjoint `MultiSlotChain` ring satisfying either Stride-2^r
    Residue-Covering or Constructive Residue-Adjuster + `MultiStepComplete (2^r)`,
    then `e = s(u, v)` CANNOT hit all `2^k`-cycles of `H`. -/
theorem no_hitting_edge_of_multiSlotChain {V : Type*}
    (H : SimpleGraph V) (u v v0 : V)
    (ring : MultiSlotChain (H.deleteEdges {s(u, v)}) v0 v0)
    (hD : ring.IsDisjoint)
    (hcrit :
      (∃ r a b : ℕ, 4 ≤ b ∧ a ≤ b ∧ (1 ≤ r → 4 ≤ a) ∧
        2 ^ r ∣ a ∧ 2 * a ≤ b + 2 ^ (r + 1) ∧
        ∀ L : ℕ, a ≤ L → L ≤ b → 2 ^ r ∣ L → MinkowskiSumOf ring.lenLists L) ∨
      (∃ (r : ℕ) (cs : List ℕ) (Bs : List (List ℕ)), 1 ≤ r ∧
        ResidueAligned ring.lenLists cs Bs ∧ MultiStepComplete (2 ^ r) Bs ∧
        4 ≤ cs.sum ∧ 2 ^ r ∣ cs.sum ∧
        cs.sum ≤ totalSpan Bs + 2 ^ (r + 1))) :
    HasPow2Cycle (H.deleteEdges {s(u, v)}) := by
  rcases hcrit with
    ⟨r, a, b, hb4, hab, hmin_r, hdvd, hspan, hcov⟩ |
    ⟨r, cs, Bs, hr, hal, hM, ha4, hdvd, hspan⟩
  · exact hasPow2Cycle_of_modDyadicCover ring hD hb4 hab hmin_r hdvd hspan hcov
  · exact hasPow2Cycle_of_residueAdjuster_multiStepComplete ring hD hr hal hM ha4 hdvd hspan

end MultiSlotChain

/-! ### Section 5: Global Unconditional Structural Existence Theorems on 2-Connected `Near2` Graphs -/

/-- Every vertex on a simple cycle `p` has two distinct neighbors belonging to `p.support`. -/
theorem cycle_two_distinct_neighbors_on_cycle {V : Type*} {G : SimpleGraph V} {v0 : V}
    (p : G.Walk v0 v0) (hcyc : p.IsCycle) {w : V} (hw : w ∈ p.support) :
    ∃ x y : V, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ G.Adj w x ∧ G.Adj w y := by
  have hlen3 : 3 ≤ p.length := hcyc.three_le_length
  have hnodup : p.support.tail.Nodup := hcyc.support_nodup
  have htail_inj : ∀ a b : ℕ, a < p.length → b < p.length →
      p.getVert (a + 1) = p.getVert (b + 1) → a = b := by
    intro a b ha hb heq
    have hlen_tail : p.support.tail.length = p.length := by
      simp [SimpleGraph.Walk.length_support]
    have ha' : a < p.support.tail.length := by omega
    have hb' : b < p.support.tail.length := by omega
    have hga : p.support.tail[a]'ha' = p.getVert (a + 1) := by
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
    have hgb : p.support.tail[b]'hb' = p.getVert (b + 1) := by
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
    have hget : p.support.tail[a]'ha' = p.support.tail[b]'hb' := by
      rw [hga, hgb, heq]
    have hfin : (⟨a, ha'⟩ : Fin p.support.tail.length) = ⟨b, hb'⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hget
    exact congrArg Fin.val hfin
  rcases List.mem_iff_getElem.mp hw with ⟨idx, hidx_lt, hidx_eq⟩
  have hidx_le : idx ≤ p.length := by
    have := p.length_support
    omega
  have hw_get : p.getVert idx = w := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hidx_le]
    exact hidx_eq
  have hex_i : ∃ i : ℕ, i < p.length ∧ p.getVert i = w := by
    by_cases hlt : idx < p.length
    · exact ⟨idx, hlt, hw_get⟩
    · have heq : idx = p.length := by omega
      subst heq
      refine ⟨0, by omega, ?_⟩
      rw [SimpleGraph.Walk.getVert_zero, ← SimpleGraph.Walk.getVert_length (w := p)]
      exact hw_get
  rcases hex_i with ⟨i, hi_lt, rfl⟩
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨p.getVert 1, p.getVert (p.length - 1), ?_,
      p.getVert_mem_support 1, p.getVert_mem_support (p.length - 1), ?_, ?_⟩
    · intro heq
      have hsub : p.length - 1 = (p.length - 2) + 1 := by omega
      rw [hsub] at heq
      have := htail_inj 0 (p.length - 2) (by omega) (by omega) heq
      omega
    · exact p.adj_getVert_succ (by omega)
    · have hadj : G.Adj (p.getVert (p.length - 1)) (p.getVert (p.length - 1 + 1)) :=
        p.adj_getVert_succ (by omega)
      have heq : p.length - 1 + 1 = p.length := by omega
      rw [heq, SimpleGraph.Walk.getVert_length] at hadj
      rw [SimpleGraph.Walk.getVert_zero]
      exact hadj.symm
  · refine ⟨p.getVert (i - 1), p.getVert (i + 1), ?_,
      p.getVert_mem_support (i - 1), p.getVert_mem_support (i + 1), ?_, ?_⟩
    · intro heq
      by_cases hi1 : i = 1
      · subst hi1
        have hv0 : p.getVert 0 = p.getVert p.length := by
          simp [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
        simp only [Nat.sub_self] at heq
        rw [hv0] at heq
        have hlen_sub : p.length = (p.length - 1) + 1 := by omega
        rw [hlen_sub] at heq
        have := htail_inj (p.length - 1) 1 (by omega) (by omega) heq
        omega
      · have hsub : i - 1 = (i - 2) + 1 := by omega
        rw [hsub] at heq
        have := htail_inj (i - 2) i (by omega) hi_lt heq
        omega
    · have hadj : G.Adj (p.getVert (i - 1)) (p.getVert (i - 1 + 1)) :=
        p.adj_getVert_succ (by omega)
      have heq : i - 1 + 1 = i := by omega
      rw [heq] at hadj
      exact hadj.symm
    · exact p.adj_getVert_succ hi_lt

/-- On any simple cycle `p` in a `Near2` graph `G`, ports `u` and `v` have ZERO external neighbors. -/
theorem near2_cycle_port_no_external_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v v0 : V}
    (hnear : IsNear2 G u v) (p : G.Walk v0 v0) (hcyc : p.IsCycle)
    {w : V} (hw : w ∈ p.support) (hport : w = u ∨ w = v)
    {z : V} (hadj : G.Adj w z) : z ∈ p.support := by
  rcases cycle_two_distinct_neighbors_on_cycle p hcyc hw with ⟨x, y, hxy, hx, hy, hwx, hwy⟩
  by_contra hz
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  have hsub : ({x, y, z} : Finset V) ⊆ G.neighborFinset w := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [SimpleGraph.mem_neighborFinset]
    rcases ha with rfl | rfl | rfl
    · exact hwx
    · exact hwy
    · exact hadj
  have hcard3 : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  have hdeg3 : 3 ≤ G.degree w := by
    rw [SimpleGraph.degree]
    calc 3 = ({x, y, z} : Finset V).card := hcard3.symm
      _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
  rcases hport with rfl | rfl
  · have := hnear.2.2.1; omega
  · have := hnear.2.2.2.1; omega

/-- On any simple cycle `p` in a subcubic graph `G`, every vertex on `p` has AT MOST ONE
    neighbor outside `p.support`. -/
theorem subcubic_cycle_at_most_one_external_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v0 : V}
    (hsub : ∀ w : V, G.degree w ≤ 3) (p : G.Walk v0 v0) (hcyc : p.IsCycle)
    {w : V} (hw : w ∈ p.support) :
    ((G.neighborFinset w).filter fun z => z ∉ p.support).card ≤ 1 := by
  rcases cycle_two_distinct_neighbors_on_cycle p hcyc hw with ⟨x, y, hxy, hx, hy, hwx, hwy⟩
  have hpair_sub : ({x, y} : Finset V) ⊆ (G.neighborFinset w).filter (fun z => z ∈ p.support) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    rcases ha with h | h
    · rw [h]; exact ⟨hwx, hx⟩
    · rw [h]; exact ⟨hwy, hy⟩
  have hpair_card : 2 ≤ ((G.neighborFinset w).filter fun z => z ∈ p.support).card := by
    have hc2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    exact hc2 ▸ Finset.card_le_card hpair_sub
  have hdisj : Disjoint ((G.neighborFinset w).filter fun z => z ∈ p.support)
      ((G.neighborFinset w).filter fun z => z ∉ p.support) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hunion : ((G.neighborFinset w).filter fun z => z ∈ p.support) ∪
      ((G.neighborFinset w).filter fun z => z ∉ p.support) ⊆ G.neighborFinset w := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter] at hz
    rcases hz with h1 | h2
    · exact h1.1
    · exact h2.1
  have hsum : ((G.neighborFinset w).filter fun z => z ∈ p.support).card +
      ((G.neighborFinset w).filter fun z => z ∉ p.support).card ≤ (G.neighborFinset w).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hdeg : (G.neighborFinset w).card ≤ 3 := hsub w
  omega

/-- Attachment vertices of a subset `K ⊆ V` on a cycle `p`. -/
def CycleAttach {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v0 : V}
    (p : G.Walk v0 v0) (K : Finset V) : Finset V :=
  p.support.toFinset.filter fun w => ∃ x ∈ K, G.Adj x w

/-- Theorem B2: Tutte bridges of ANY simple cycle in a subcubic graph have
    PAIRWISE DISJOINT attachment sets on the cycle. -/
theorem subcubic_cycle_bridges_disjoint_attachments {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v0 : V}
    (hsub : ∀ w : V, G.degree w ≤ 3) (p : G.Walk v0 v0) (hcyc : p.IsCycle)
    (K1 K2 : Finset V) (hdisjK : Disjoint K1 K2)
    (hK1_out : ∀ x ∈ K1, x ∉ p.support) (hK2_out : ∀ x ∈ K2, x ∉ p.support) :
    Disjoint (CycleAttach G p K1) (CycleAttach G p K2) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [CycleAttach, Finset.mem_filter, List.mem_toFinset] at hw1 hw2
  rcases hw1 with ⟨hw_sup, x1, hx1K, hx1w⟩
  rcases hw2 with ⟨_, x2, hx2K, hx2w⟩
  have hne : x1 ≠ x2 := fun h => Finset.disjoint_left.mp hdisjK hx1K (h ▸ hx2K)
  have hsub2 : ({x1, x2} : Finset V) ⊆ (G.neighborFinset w).filter (fun z => z ∉ p.support) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    rcases ha with h | h
    · rw [h]; exact ⟨hx1w.symm, hK1_out x1 hx1K⟩
    · rw [h]; exact ⟨hx2w.symm, hK2_out x2 hx2K⟩
  have h2 : 2 ≤ ((G.neighborFinset w).filter fun z => z ∉ p.support).card := by
    have hc2 : ({x1, x2} : Finset V).card = 2 := Finset.card_pair hne
    exact hc2 ▸ Finset.card_le_card hsub2
  have h1 := subcubic_cycle_at_most_one_external_neighbor G hsub p hcyc hw_sup
  omega

/-- Theorem B3 (Crown Jewel Global Structural Existence Theorem):
    In `G = H - e` (`H` 3-edge-connected cubic), for ANY `u`-`v` simple cycle `p` and ANY
    nonempty closed component `K` of `G - V(p)`, `K` has AT LEAST 3 DISTINCT ATTACHMENT VERTICES
    on `p`, none of which is `u` or `v`. -/
theorem near2_uv_cycle_bridge_attachments_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : IsCubic H) (h3 : IsKEdgeConn H 3)
    {u v v0 : V} (huv : H.Adj u v)
    (p : (H.deleteEdges {s(u, v)}).Walk v0 v0) (hcyc : p.IsCycle)
    (hu_mem : u ∈ p.support) (hv_mem : v ∈ p.support)
    (K : Finset V) (hK_ne : K.Nonempty)
    (hK_out : ∀ x ∈ K, x ∉ p.support)
    (hK_closed : ∀ x ∈ K, ∀ y : V, (H.deleteEdges {s(u, v)}).Adj x y → y ∈ K ∨ y ∈ p.support) :
    3 ≤ (CycleAttach (H.deleteEdges {s(u, v)}) p K).card ∧
      u ∉ CycleAttach (H.deleteEdges {s(u, v)}) p K ∧
      v ∉ CycleAttach (H.deleteEdges {s(u, v)}) p K := by
  classical
  have hnear : IsNear2 (H.deleteEdges {s(u, v)}) u v :=
    cubic_deleteEdge_isNear2_local H hH huv
  have hsub : ∀ w : V, (H.deleteEdges {s(u, v)}).degree w ≤ 3 := by
    intro w
    by_cases hwu : w = u
    · subst hwu; have := hnear.2.2.1; omega
    · by_cases hwv : w = v
      · subst hwv; have := hnear.2.2.2.1; omega
      · have := hnear.2.2.2.2 w hwu hwv; omega
  have hu_notK : u ∉ K := fun h => hK_out u h hu_mem
  have hv_notK : v ∉ K := fun h => hK_out v h hv_mem
  have hKc_ne : Kᶜ.Nonempty := ⟨u, Finset.mem_compl.mpr hu_notK⟩
  have hcutH : 3 ≤ (CutEdges H K).card := h3 K hK_ne hKc_ne
  have hcutEq : (CutEdges (H.deleteEdges {s(u, v)}) K).card = (CutEdges H K).card :=
    cutEdges_deleteEdge_card_eq_same_side_local H u v K
      ⟨fun h => absurd h hu_notK, fun h => absurd h hv_notK⟩
  have hcard_le : (CutEdges (H.deleteEdges {s(u, v)}) K).card ≤
      (CycleAttach (H.deleteEdges {s(u, v)}) p K).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro ⟨x, w⟩ hxw
      simp only [CutEdges, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl] at hxw
      rcases hK_closed x hxw.1.1 w hxw.2 with hwK | hw_sup
      · exact absurd hwK hxw.1.2
      · simp only [CycleAttach, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hw_sup, x, hxw.1.1, hxw.2⟩
    · intro ⟨x1, w1⟩ h1 ⟨x2, w2⟩ h2 hsnd
      simp only at hsnd
      subst hsnd
      simp only [CutEdges, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl] at h1 h2
      have hw_sup : w1 ∈ p.support := by
        rcases hK_closed x1 h1.1.1 w1 h1.2 with hwK | hsup
        · exact absurd hwK h1.1.2
        · exact hsup
      have hx_eq : x1 = x2 := by
        by_contra hne
        have hsub2 : ({x1, x2} : Finset V) ⊆
            ((H.deleteEdges {s(u, v)}).neighborFinset w1).filter (fun z => z ∉ p.support) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          rcases ha with h | h
          · rw [h]; exact ⟨h1.2.symm, hK_out x1 h1.1.1⟩
          · rw [h]; exact ⟨h2.2.symm, hK_out x2 h2.1.1⟩
        have h2c : 2 ≤ (((H.deleteEdges {s(u, v)}).neighborFinset w1).filter
            fun z => z ∉ p.support).card := by
          have hc2 : ({x1, x2} : Finset V).card = 2 := Finset.card_pair hne
          exact hc2 ▸ Finset.card_le_card hsub2
        have h1c := subcubic_cycle_at_most_one_external_neighbor
          (H.deleteEdges {s(u, v)}) hsub p hcyc hw_sup
        omega
      exact Prod.ext hx_eq rfl
  refine ⟨by omega, ?_, ?_⟩
  · intro hu_att
    simp only [CycleAttach, Finset.mem_filter, List.mem_toFinset] at hu_att
    rcases hu_att with ⟨_, x, hxK, hxu⟩
    exact hK_out x hxK
      (near2_cycle_port_no_external_neighbor (H.deleteEdges {s(u, v)}) hnear p hcyc hu_mem
        (Or.inl rfl) hxu.symm)
  · intro hv_att
    simp only [CycleAttach, Finset.mem_filter, List.mem_toFinset] at hv_att
    rcases hv_att with ⟨_, x, hxK, hxv⟩
    exact hK_out x hxK
      (near2_cycle_port_no_external_neighbor (H.deleteEdges {s(u, v)}) hnear p hcyc hv_mem
        (Or.inr rfl) hxv.symm)

/-- Helper: every internal vertex of a simple path has two distinct incident edges in `p.edges`. -/
lemma path_internal_two_distinct_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {w : V}
    (hw : w ∈ p.support) (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ x y : V, x ≠ y ∧ s(w, x) ∈ p.edges ∧ s(w, y) ∈ p.edges ∧ G.Adj w x ∧ G.Adj w y := by
  rcases List.mem_iff_getElem.mp hw with ⟨i, hi_lt, hi_eq⟩
  have hi_le : i ≤ p.length := by
    have := p.length_support
    omega
  have hw_get : p.getVert i = w := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hi_le]
    exact hi_eq
  have hi_pos : 0 < i := by
    by_contra h0
    have : i = 0 := by omega
    subst this
    rw [SimpleGraph.Walk.getVert_zero] at hw_get
    exact hwu hw_get.symm
  have hi_lt_len : i < p.length := by
    by_contra hge
    have : i = p.length := by omega
    subst this
    rw [SimpleGraph.Walk.getVert_length] at hw_get
    exact hwv hw_get.symm
  refine ⟨p.getVert (i - 1), p.getVert (i + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hnodup : p.support.Nodup := hp.support_nodup
    have h1 : i - 1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have h2 : i + 1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hget : p.support[i - 1]'h1 = p.support[i + 1]'h2 := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
      exact heq
    have hfin : (⟨i - 1, h1⟩ : Fin p.support.length) = ⟨i + 1, h2⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hget
    have hval : i - 1 = i + 1 := congrArg Fin.val hfin
    omega
  · have hmem : p.edges[i - 1]'(by rw [SimpleGraph.Walk.length_edges]; omega) ∈ p.edges :=
      List.getElem_mem ..
    rw [getElem_edges_local p (by rw [SimpleGraph.Walk.length_edges]; omega)] at hmem
    have heq : i - 1 + 1 = i := by omega
    rw [heq, hw_get, Sym2.eq_swap] at hmem
    exact hmem
  · have hmem : p.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; omega) ∈ p.edges :=
      List.getElem_mem ..
    rw [getElem_edges_local p (by rw [SimpleGraph.Walk.length_edges]; omega), hw_get] at hmem
    exact hmem
  · have hadj := p.adj_getVert_succ (i := i - 1) (by omega)
    have heq : i - 1 + 1 = i := by omega
    rw [heq, hw_get] at hadj
    exact hadj.symm
  · have hadj := p.adj_getVert_succ hi_lt_len
    rw [hw_get] at hadj
    exact hadj

/-- Theorem B5a: In ANY subcubic graph `G`, two edge-disjoint simple `u`-`v` paths are
    AUTOMATICALLY internally vertex-disjoint! -/
theorem subcubic_edgeDisjoint_uv_paths_internally_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ w : V, G.degree w ≤ 3) {u v : V}
    (p1 p2 : G.Walk u v) (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hed : List.Disjoint p1.edges p2.edges) :
    ∀ w : V, w ∈ p1.support → w ∈ p2.support → w = u ∨ w = v := by
  intro w hw1 hw2
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hwu, hwv⟩
  rcases path_internal_two_distinct_edges p1 hp1 hw1 hwu hwv with
    ⟨x1, y1, hxy1, hx1e, hy1e, hx1a, hy1a⟩
  rcases path_internal_two_distinct_edges p2 hp2 hw2 hwu hwv with
    ⟨x2, y2, hxy2, hx2e, hy2e, hx2a, hy2a⟩
  have h12_1 : x1 ≠ x2 := fun h => hed (h ▸ hx1e) hx2e
  have h12_2 : x1 ≠ y2 := fun h => hed (h ▸ hx1e) hy2e
  have h12_3 : y1 ≠ x2 := fun h => hed (h ▸ hy1e) hx2e
  have h12_4 : y1 ≠ y2 := fun h => hed (h ▸ hy1e) hy2e
  have hsub4 : ({x1, y1, x2, y2} : Finset V) ⊆ G.neighborFinset w := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [SimpleGraph.mem_neighborFinset]
    rcases ha with rfl | rfl | rfl | rfl
    · exact hx1a
    · exact hy1a
    · exact hx2a
    · exact hy2a
  have hcard4 : ({x1, y1, x2, y2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy2]
    · simp [h12_3, h12_4]
    · simp [hxy1, h12_1, h12_2]
  have hdeg4 : 4 ≤ G.degree w := by
    rw [SimpleGraph.degree]
    calc 4 = ({x1, y1, x2, y2} : Finset V).card := hcard4.symm
      _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub4
  have := hsub w
  omega

/-- Theorem B5b: In ANY subcubic graph `G`, two edge-disjoint simple `u`-`v` paths with
    `3 ≤ p1.length + p2.length` glue directly into a genuine `SimpleGraph.Walk.IsCycle`
    containing both `u` and `v`. -/
theorem subcubic_uv_cycle_of_edgeDisjoint_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ w : V, G.degree w ≤ 3) {u v : V}
    (p1 p2 : G.Walk u v) (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hed : List.Disjoint p1.edges p2.edges)
    (hlen : 3 ≤ p1.length + p2.length) :
    (p1.append p2.reverse).IsCycle ∧
      u ∈ (p1.append p2.reverse).support ∧
      v ∈ (p1.append p2.reverse).support := by
  have hint := subcubic_edgeDisjoint_uv_paths_internally_disjoint G hsub p1 p2 hp1 hp2 hed
  have hnodup1 : p1.support.tail.Nodup := hp1.support_nodup.sublist (List.tail_sublist _)
  have hnodup2 : p2.reverse.support.tail.Nodup :=
    hp2.reverse.support_nodup.sublist (List.tail_sublist _)
  have hdisj_tail : ∀ a ∈ p1.support.tail, ∀ b ∈ p2.reverse.support.tail, a ≠ b := by
    intro w hw1 b hb hwb
    subst hwb
    have hw1_sup : w ∈ p1.support := List.mem_of_mem_tail hw1
    have hw2_sup : w ∈ p2.support := by
      have := List.mem_of_mem_tail hb
      simpa [SimpleGraph.Walk.support_reverse] using this
    rcases hint w hw1_sup hw2_sup with hwu | hwv
    · subst hwu
      have hcons : p1.support = w :: p1.support.tail := by
        cases p1 <;> rfl
      have hnd1 := hp1.support_nodup
      rw [hcons, List.nodup_cons] at hnd1
      exact hnd1.1 hw1
    · subst hwv
      have hcons : p2.reverse.support = w :: p2.reverse.support.tail := by
        generalize p2.reverse = q
        cases q <;> rfl
      have hnd := hp2.reverse.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hb
  have hnodup_app : (p1.append p2.reverse).support.tail.Nodup := by
    rw [SimpleGraph.Walk.support_append,
      List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
    exact List.nodup_append.mpr ⟨hnodup1, hnodup2, hdisj_tail⟩
  have hlen_app : 3 ≤ (p1.append p2.reverse).length := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    exact hlen
  refine ⟨isCycle_of_support_tail_nodup (p1.append p2.reverse) hlen_app hnodup_app, ?_, ?_⟩
  · exact SimpleGraph.Walk.start_mem_support _
  · rw [SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support p1)

/-- Bridge-to-MultiSlot Lift Theorem:
    Any cycle decomposed into `a1 : G.Walk x y` and `a2 : G.Walk y x` plus ANY list of
    external simple `x`-`y` paths `extPaths` through a bridge disjoint from `a2.support.tail`
    constructs an explicit `IsDisjoint` `MultiSlotChain G x x`. -/
theorem ear_addition_creates_multiSlotChain {V : Type*} {G : SimpleGraph V} {x y : V}
    (a1 : G.Walk x y) (a2 : G.Walk y x) (extPaths : List (G.Walk x y))
    (ha1_nd : a1.support.tail.Nodup) (ha2_nd : a2.support.tail.Nodup)
    (ha12_disj : List.Disjoint a1.support.tail a2.support.tail)
    (hext : ∀ q ∈ extPaths, q.support.tail.Nodup ∧ List.Disjoint q.support.tail a2.support.tail) :
    let ring : MultiSlotChain G x x :=
      MultiSlotChain.cons (a1 :: extPaths) (MultiSlotChain.cons [a2] (MultiSlotChain.nil x))
    ring.IsDisjoint ∧
      ∀ q ∈ (a1 :: extPaths), 3 ≤ q.length + a2.length →
        ∃ p : G.Walk x x, p.IsCycle ∧ p.length = q.length + a2.length := by
  dsimp only
  have hD : (MultiSlotChain.cons (a1 :: extPaths)
      (MultiSlotChain.cons [a2] (MultiSlotChain.nil x))).IsDisjoint := by
    refine ⟨?_, ?_, trivial⟩
    · intro p hp
      simp only [MultiSlotChain.tailVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨ha1_nd, ha12_disj⟩
      · exact hext p hmem
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨ha2_nd, by simp [MultiSlotChain.tailVerts]⟩
  refine ⟨hD, ?_⟩
  intro q hq hlen3
  have hM : MinkowskiSumOf
      (MultiSlotChain.cons (a1 :: extPaths)
        (MultiSlotChain.cons [a2] (MultiSlotChain.nil x))).lenLists (q.length + a2.length) := by
    simp only [MultiSlotChain.lenLists, MinkowskiSumOf]
    refine ⟨q.length, List.mem_map_of_mem hq, Nat.le_add_right _ _, ?_⟩
    refine ⟨a2.length, by simp, by omega, by omega⟩
  exact MultiSlotChain.exists_cycle_of_minkowskiSum _ hD hM hlen3

/-- Unconditional Cycle Existence in Every Graph with `δ(G) ≥ 2`:
    Every finite nonempty simple graph `G` with `∀ w, 2 ≤ G.degree w` has a simple cycle. -/
theorem exists_cycle_of_min_deg_ge_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ w : V, 2 ≤ G.degree w) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
  classical
  have hex_len : ∃ n : ℕ, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact ⟨0, v0, v0, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  have hbd : ∀ n : ℕ, (∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n) →
      n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩
    have h1 : p.support.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]
      exact Finset.card_le_univ _
    have h2 := p.length_support
    omega
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have hSne : S.Nonempty := by
    rcases hex_len with ⟨n, hn⟩
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd n hn; omega), hn⟩⟩
  set M := S.max' hSne
  have hM_mem : M ∈ S := Finset.max'_mem S hSne
  rcases (Finset.mem_filter.mp hM_mem).2 with ⟨u, v, p, hp, hplen⟩
  have hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ M := by
    intro a b q hq
    have hq_mem : q.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbd q.length ⟨a, b, q, hq, rfl⟩; omega),
       ⟨a, b, q, hq, rfl⟩⟩
    exact Finset.le_max' S q.length hq_mem
  have hnb_in : ∀ w : V, G.Adj v w → w ∈ p.support := by
    intro w hvw
    by_contra hw
    let p' : G.Walk u w := p.concat hvw
    have hp' : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
      exact List.nodup_append.mpr ⟨hp.support_nodup, List.nodup_singleton w,
        fun a ha b hb hab => by
          simp only [List.mem_singleton] at hb
          subst hb; subst hab; exact hw ha⟩
    have hlen' : p'.length = M + 1 := by
      rw [SimpleGraph.Walk.length_concat, hplen]
    have := hmax u w p' hp'
    omega
  have hdeg_v : 2 ≤ (G.neighborFinset v).card := hdeg v
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    have hcard_sup : p.support.toFinset.card ≤ 2 := by
      calc p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
        _ = p.length + 1 := p.length_support
        _ ≤ 2 := by omega
    have hsub : G.neighborFinset v ⊆ p.support.toFinset.erase v := by
      intro w hw
      simp only [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, List.mem_toFinset.mpr (hnb_in w hw)⟩
    have hv_in : v ∈ p.support.toFinset := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support p)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_in] at h1
    omega
  have hex_w : ∃ w ∈ G.neighborFinset v, w ≠ p.getVert (p.length - 1) := by
    have hne_er : ((G.neighborFinset v).erase (p.getVert (p.length - 1))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard_er : ((G.neighborFinset v).erase (p.getVert (p.length - 1))).card = 0 := by
        rw [hemp]; rfl
      have hle1 : (G.neighborFinset v).card ≤ 1 := by
        by_cases hmem : p.getVert (p.length - 1) ∈ G.neighborFinset v
        · rw [Finset.card_erase_of_mem hmem] at hcard_er; omega
        · rw [Finset.erase_eq_of_notMem hmem] at hcard_er; omega
      omega
    rcases hne_er with ⟨w, hw⟩
    exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
  rcases hex_w with ⟨w, hw_nb, hw_ne_prev⟩
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw_nb
  have hw_sup : w ∈ p.support := hnb_in w hvw
  have hw_ne_v : w ≠ v := (G.ne_of_adj hvw).symm
  let q : G.Walk w v := p.dropUntil w hw_sup
  have hq_path : q.IsPath := hp.dropUntil hw_sup
  have hq_len : 2 ≤ q.length := by
    have hq_ne0 : q.length ≠ 0 := fun h0 => hw_ne_v (eq_of_walk_length_zero_local q h0)
    have hq_ne1 : q.length ≠ 1 := by
      intro h1
      have htake_drop : (p.takeUntil w hw_sup).append q = p := SimpleGraph.Walk.take_spec p hw_sup
      have hlen_sum : (p.takeUntil w hw_sup).length + q.length = p.length := by
        have hlen_eq := congrArg SimpleGraph.Walk.length htake_drop
        rw [SimpleGraph.Walk.length_append] at hlen_eq
        exact hlen_eq
      have hget_w : p.getVert (p.takeUntil w hw_sup).length = w := by
        have hspec := congrArg (fun r => r.getVert (p.takeUntil w hw_sup).length) htake_drop
        rw [SimpleGraph.Walk.getVert_append] at hspec
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hspec
        exact hspec.symm
      have hidx : (p.takeUntil w hw_sup).length = p.length - 1 := by omega
      rw [hidx] at hget_w
      exact hw_ne_prev hget_w.symm
    omega
  let cyc : G.Walk w w := q.concat hvw
  have hcyc_len : 3 ≤ cyc.length := by
    rw [SimpleGraph.Walk.length_concat]; omega
  have hcyc_tail : cyc.support.tail.Nodup := by
    have hq_cons : q.support = w :: q.support.tail := by
      cases q <;> rfl
    have hq_nd := hq_path.support_nodup
    rw [hq_cons, List.nodup_cons] at hq_nd
    rw [SimpleGraph.Walk.support_concat, hq_cons]
    simp only [List.cons_append, List.tail_cons]
    exact List.nodup_append.mpr ⟨hq_nd.2, List.nodup_singleton w,
      fun a ha b hb hab => by
        simp only [List.mem_singleton] at hb
        subst hb; subst hab; exact hq_nd.1 ha⟩
  exact ⟨w, cyc, isCycle_of_support_tail_nodup cyc hcyc_len hcyc_tail⟩

/-- Corollary: Every `Near2` graph `G = H - e` (`H` cubic, `H.Adj u v`) unconditionally
    contains a simple cycle. -/
theorem near2_exists_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : IsCubic H) {u v : V} (huv : H.Adj u v) :
    ∃ (v0 : V) (p : (H.deleteEdges {s(u, v)}).Walk v0 v0), p.IsCycle := by
  classical
  have : Nonempty V := ⟨u⟩
  have hnear := cubic_deleteEdge_isNear2_local H hH huv
  refine exists_cycle_of_min_deg_ge_two (H.deleteEdges {s(u, v)}) ?_
  intro w
  by_cases hwu : w = u
  · subst hwu; have := hnear.2.2.1; omega
  · by_cases hwv : w = v
    · subst hwv; have := hnear.2.2.2.1; omega
    · have := hnear.2.2.2.2 w hwu hwv; omega

end E64Wave12Agent2
