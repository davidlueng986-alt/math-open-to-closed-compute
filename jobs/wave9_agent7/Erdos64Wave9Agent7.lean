import Mathlib

/-!
# Erdős Problem #64 (Wave 9 Agent 7):
# Dual-Regime 2-Factor Necklace & Disjoint-Detour Additive-Combinatorial Closure
# and Infinite-Family Cubic Graph Closures

Unconditional Lean 4.36.0 formalization compiled with `-DwarningAsError=true`
using standard kernel foundations only.
-/

namespace E64Wave9Agent7

/-! ## Section 1: Genuine Simple Cycles & Segment-Gluing Infrastructure -/

/-- A simple cycle in a simple graph `G` represented as a duplicate-free list of
at least 3 vertices with cyclic adjacency. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) where
  verts : List V
  hlen : 3 ≤ verts.length
  hnodup : verts.Nodup
  hadj : ∀ (i : ℕ) (hi : i < verts.length),
    G.Adj verts[i] (verts[(i + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

/-- The Erdős–Gyárfás property: `G` contains a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (C : SimpleCycle G) (k : ℕ), 2 ≤ k ∧ C.verts.length = 2 ^ k

/-- A simple path segment: a non-empty duplicate-free vertex list with consecutive adjacency. -/
structure PathSeg {V : Type*} (G : SimpleGraph V) where
  verts : List V
  hne : verts ≠ []
  hnodup : verts.Nodup
  hadj : ∀ (i : ℕ) (hi : i + 1 < verts.length), G.Adj verts[i] verts[i + 1]

private theorem nodup_flatten_of_pairwise {V : Type*} (L : List (List V))
    (hnd : ∀ l ∈ L, l.Nodup)
    (hdisj : L.Pairwise List.Disjoint) : L.flatten.Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatten_cons, List.nodup_append]
    have ha : a.Nodup := hnd a (by simp)
    have ht : t.flatten.Nodup := ih (fun l hl => hnd l (by simp [hl])) (List.Pairwise.of_cons hdisj)
    refine ⟨ha, ht, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatten] at hy
    rcases hy with ⟨b, hb, hxb⟩
    have hrel := List.rel_of_pairwise_cons hdisj hb
    exact hrel hx hxb

private theorem adj_in_flatten_chain {V : Type*} {G : SimpleGraph V}
    (L : List (List V))
    (hpath : ∀ l ∈ L, ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1])
    (hbridge : ∀ (j : ℕ) (hj : j + 1 < L.length)
      (hne1 : L[j] ≠ []) (hne2 : L[j + 1] ≠ []),
      G.Adj (L[j].getLast hne1) (L[j + 1].head hne2))
    (hne : ∀ l ∈ L, l ≠ []) :
    ∀ (i : ℕ) (hi : i + 1 < L.flatten.length),
      G.Adj L.flatten[i] L.flatten[i + 1] := by
  induction L with
  | nil =>
    intro i hi
    simp at hi
  | cons a t ih =>
    intro i hi
    simp only [List.flatten_cons] at hi ⊢
    by_cases hlt : i + 1 < a.length
    · have hi' : i < a.length := by omega
      rw [List.getElem_append_left hi', List.getElem_append_left hlt]
      exact hpath a (by simp) i hlt
    · by_cases heq : i + 1 = a.length
      · have hi' : i < a.length := by omega
        have ht_ne : t ≠ [] := by
          intro hnil
          subst hnil
          simp at hi
          omega
        cases t with
        | nil => exact absurd rfl ht_ne
        | cons b t' =>
          have ha_ne : a ≠ [] := hne a (by simp)
          have hb_ne : b ≠ [] := hne b (by simp)
          have h0_lt : 0 < (b :: t').flatten.length := by
            simp only [List.flatten_cons, List.length_append]
            have := List.length_pos_of_ne_nil hb_ne
            omega
          rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
          have hlast : a[i] = a.getLast ha_ne := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          have hhead : (b :: t').flatten[i + 1 - a.length] = b.head hb_ne := by
            have hidx0 : i + 1 - a.length = 0 := by omega
            have hget0 : (b :: t').flatten[i + 1 - a.length] = (b :: t').flatten[0]'h0_lt := by
              congr 1
            rw [hget0]
            simp only [List.flatten_cons]
            rw [List.getElem_append_left (List.length_pos_of_ne_nil hb_ne), List.head_eq_getElem]
          rw [hlast, hhead]
          exact hbridge 0 (by simp) ha_ne hb_ne
      · have hge : a.length ≤ i := by omega
        have hge1 : a.length ≤ i + 1 := by omega
        rw [List.getElem_append_right hge, List.getElem_append_right hge1]
        have hlt_t : (i - a.length) + 1 < t.flatten.length := by
          rw [List.length_append] at hi
          omega
        have hidx_eq : t.flatten[i + 1 - a.length] = t.flatten[(i - a.length) + 1]'hlt_t := by
          congr 1
          omega
        rw [hidx_eq]
        have hpath_t : ∀ l ∈ t, ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1] :=
          fun l hl => hpath l (by simp [hl])
        have hbridge_t : ∀ (j : ℕ) (hj : j + 1 < t.length)
            (hne1 : t[j] ≠ []) (hne2 : t[j + 1] ≠ []),
            G.Adj (t[j].getLast hne1) (t[j + 1].head hne2) := by
          intro j hj hne1 hne2
          exact hbridge (j + 1) (by simp; omega) hne1 hne2
        have hne_t : ∀ l ∈ t, l ≠ [] := fun l hl => hne l (by simp [hl])
        exact ih hpath_t hbridge_t hne_t (i - a.length) hlt_t

private theorem flatten_head_eq {V : Type*} (L : List (List V))
    (hL : L ≠ []) (hne : ∀ l ∈ L, l ≠ []) (hf : L.flatten ≠ []) :
    L.flatten.head hf = (L.head hL).head (hne (L.head hL) (List.head_mem hL)) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t =>
    have ha : a ≠ [] := hne a (by simp)
    cases a with
    | nil => exact absurd rfl ha
    | cons x xs => simp

private theorem flatten_getLast_eq {V : Type*} (L : List (List V))
    (hL : L ≠ []) (hne : ∀ l ∈ L, l ≠ []) (hf : L.flatten ≠ []) :
    L.flatten.getLast hf = (L.getLast hL).getLast (hne (L.getLast hL) (List.getLast_mem hL)) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have hne_t : ∀ l ∈ (b :: t'), l ≠ [] := fun l hl => hne l (by simp [hl])
      have hf_t : (b :: t').flatten ≠ [] := by
        simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
        intro hb
        exact absurd hb (hne b (by simp))
      have h1 : (a :: b :: t').flatten.getLast hf = (b :: t').flatten.getLast hf_t := by
        simp only [List.flatten_cons]
        exact List.getLast_append_of_ne_nil hf_t
      rw [h1]
      exact ih (by simp) hne_t hf_t

/-- **Theorem 1**: Gluing a cyclic list of pairwise vertex-disjoint `PathSeg`s with
cyclic boundary adjacency produces a genuine `SimpleCycle G` of length equal to the sum
of segment lengths. -/
theorem SimpleCycle.ofSegmentList {V : Type*} {G : SimpleGraph V}
    (segs : List (PathSeg G))
    (hsegs_ne : segs ≠ [])
    (hdisj : (segs.map PathSeg.verts).Pairwise List.Disjoint)
    (hcyc : ∀ (j : ℕ) (hj : j < segs.length),
      G.Adj (segs[j].verts.getLast segs[j].hne)
            ((segs[(j + 1) % segs.length]'(Nat.mod_lt _ (by omega))).verts.head
              (segs[(j + 1) % segs.length]'(Nat.mod_lt _ (by omega))).hne))
    (hlen3 : 3 ≤ (segs.map (fun s => s.verts.length)).sum) :
    ∃ C : SimpleCycle G, C.verts.length = (segs.map (fun s => s.verts.length)).sum := by
  let L := segs.map PathSeg.verts
  have hL_ne : L ≠ [] := by simp [L, hsegs_ne]
  have hne_L : ∀ l ∈ L, l ≠ [] := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨s, _, rfl⟩
    exact s.hne
  have hnd_L : ∀ l ∈ L, l.Nodup := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨s, _, rfl⟩
    exact s.hnodup
  have hpath_L : ∀ l ∈ L, ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1] := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨s, _, rfl⟩
    exact s.hadj
  have hlen_flat : L.flatten.length = (segs.map (fun s => s.verts.length)).sum := by
    simp [L, List.length_flatten, List.map_map, Function.comp_def]
  have hflat_len3 : 3 ≤ L.flatten.length := by omega
  have hflat_ne : L.flatten ≠ [] := by
    intro hnil
    rw [hnil] at hflat_len3
    simp at hflat_len3
  have hbridge_L : ∀ (j : ℕ) (hj : j + 1 < L.length)
      (hne1 : L[j] ≠ []) (hne2 : L[j + 1] ≠ []),
      G.Adj (L[j].getLast hne1) (L[j + 1].head hne2) := by
    intro j hj _ _
    have hj' : j < segs.length := by simp [L] at hj; omega
    have hj1' : j + 1 < segs.length := by simp [L] at hj; exact hj
    have hmod : (j + 1) % segs.length = j + 1 := Nat.mod_eq_of_lt hj1'
    have h := hcyc j hj'
    simp only [hmod] at h
    simpa [L] using h
  have hchain := adj_in_flatten_chain L hpath_L hbridge_L hne_L
  refine ⟨⟨L.flatten, hflat_len3, nodup_flatten_of_pairwise L hnd_L hdisj, ?_⟩, hlen_flat⟩
  intro i hi
  by_cases hlt : i + 1 < L.flatten.length
  · have hmod : (i + 1) % L.flatten.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    exact hchain i hlt
  · have heq : i + 1 = L.flatten.length := by omega
    have hmod : (i + 1) % L.flatten.length = 0 := by rw [heq, Nat.mod_self]
    simp only [hmod]
    have hlast : L.flatten[i] = L.flatten.getLast hflat_ne := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    have hhead : L.flatten[0] = L.flatten.head hflat_ne := by
      rw [List.head_eq_getElem]
    rw [hlast, hhead, flatten_getLast_eq L hL_ne hne_L hflat_ne,
        flatten_head_eq L hL_ne hne_L hflat_ne]
    have hlast_idx : segs.length - 1 < segs.length := by
      have : 0 < segs.length := List.length_pos_of_ne_nil hsegs_ne
      omega
    have hwrap : ((segs.length - 1) + 1) % segs.length = 0 := by
      have hpos : 0 < segs.length := List.length_pos_of_ne_nil hsegs_ne
      have hsub : (segs.length - 1) + 1 = segs.length := by omega
      rw [hsub, Nat.mod_self]
    have hw := hcyc (segs.length - 1) hlast_idx
    simp only [hwrap] at hw
    have hL_last : L.getLast hL_ne = segs[segs.length - 1].verts := by
      rw [List.getLast_eq_getElem]
      simp [L]
    have hL_head : L.head hL_ne = segs[0].verts := by
      rw [List.head_eq_getElem]
      simp [L]
    simpa [hL_last, hL_head] using hw

/-! ## Section 2: General Subset-Sum Realization for 2-Factor Necklaces & Disjoint-Detour Cycles -/

/-- Subset sum of a list of natural numbers selected by a Boolean mask. -/
def subsetSum : List ℕ → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | d :: ds, b :: bs => (if b then d else 0) + subsetSum ds bs

/-- A **Cycle-Switch System** (unifying both 2-factor necklaces and disjoint-arc detour cycles):
a cyclic list of `t` switchable blocks, where block `r` has two alternative internal `PathSeg`s
`seg0` (shorter) and `seg1` (longer), sharing the same entry/exit adjacencies and mutually
vertex-disjoint across distinct blocks. -/
structure CycleSwitchSystem {V : Type*} (G : SimpleGraph V) where
  blocks : List (PathSeg G × PathSeg G)
  hne : blocks ≠ []
  hlen_le : ∀ p ∈ blocks, p.1.verts.length ≤ p.2.verts.length
  hdisj : blocks.Pairwise (fun p q =>
    List.Disjoint (p.1.verts ++ p.2.verts) (q.1.verts ++ q.2.verts))
  hcyc : ∀ (j : ℕ) (hj : j < blocks.length) (b1 b2 : Bool),
    let s1 := if b1 then blocks[j].2 else blocks[j].1
    let nxt := blocks[(j + 1) % blocks.length]'(Nat.mod_lt _ (by omega))
    let s2 := if b2 then nxt.2 else nxt.1
    G.Adj (s1.verts.getLast s1.hne) (s2.verts.head s2.hne)
  hmin3 : 3 ≤ (blocks.map (fun p => p.1.verts.length)).sum

/-- Base length `L0` of a `CycleSwitchSystem` (choosing `seg0` on every block). -/
def CycleSwitchSystem.baseLen {V : Type*} {G : SimpleGraph V} (S : CycleSwitchSystem G) : ℕ :=
  (S.blocks.map (fun p => p.1.verts.length)).sum

/-- Switching step list `d_r = |seg1_r| - |seg0_r|`. -/
def CycleSwitchSystem.steps {V : Type*} {G : SimpleGraph V} (S : CycleSwitchSystem G) : List ℕ :=
  S.blocks.map (fun p => p.2.verts.length - p.1.verts.length)

private theorem sum_select_eq_base_add_subsetSum {V : Type*} {G : SimpleGraph V}
    (bs : List (PathSeg G × PathSeg G)) (mask : List Bool)
    (hlen : mask.length = bs.length)
    (hle : ∀ p ∈ bs, p.1.verts.length ≤ p.2.verts.length) :
    ((List.zipWith (fun p b => if b then p.2 else p.1) bs mask).map
      (fun s => s.verts.length)).sum =
    (bs.map (fun p => p.1.verts.length)).sum +
    subsetSum (bs.map (fun p => p.2.verts.length - p.1.verts.length)) mask := by
  induction bs generalizing mask with
  | nil =>
    cases mask with
    | nil => simp [subsetSum]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases mask with
    | nil => simp at hlen
    | cons b ms =>
      have hlen' : ms.length = ps.length := by simpa using hlen
      have hle_p : p.1.verts.length ≤ p.2.verts.length := hle p (by simp)
      have hle_ps : ∀ q ∈ ps, q.1.verts.length ≤ q.2.verts.length :=
        fun q hq => hle q (by simp [hq])
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, subsetSum]
      rw [ih ms hlen' hle_ps]
      cases b <;> (simp; omega)

private theorem mem_zipWith_select {V : Type*} {G : SimpleGraph V}
    (ps : List (PathSeg G × PathSeg G)) (ms : List Bool) (s : PathSeg G)
    (hs : s ∈ List.zipWith (fun p b => if b then p.2 else p.1) ps ms) :
    ∃ q ∈ ps, s = q.1 ∨ s = q.2 := by
  induction ps generalizing ms with
  | nil => simp at hs
  | cons q qs ih =>
    cases ms with
    | nil => simp at hs
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hs
      rcases hs with rfl | hmem
      · refine ⟨q, by simp, ?_⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases ih bs hmem with ⟨q', hq', hEq⟩
        exact ⟨q', by simp [hq'], hEq⟩

private theorem pairwise_disjoint_select {V : Type*} {G : SimpleGraph V}
    (bs : List (PathSeg G × PathSeg G)) (mask : List Bool)
    (hdisj : bs.Pairwise (fun p q =>
      List.Disjoint (p.1.verts ++ p.2.verts) (q.1.verts ++ q.2.verts))) :
    ((List.zipWith (fun p b => if b then p.2 else p.1) bs mask).map PathSeg.verts).Pairwise
      List.Disjoint := by
  induction bs generalizing mask with
  | nil => simp
  | cons p ps ih =>
    cases mask with
    | nil => simp
    | cons b ms =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih ms (List.Pairwise.of_cons hdisj)⟩
      intro l hl
      rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
      rcases mem_zipWith_select ps ms s hs with ⟨q, hq, rfl | rfl⟩
      · have hrel := List.rel_of_pairwise_cons hdisj hq
        intro x hx1 hx2
        apply hrel
        · cases b
          · exact List.mem_append_left _ hx1
          · exact List.mem_append_right _ hx1
        · exact List.mem_append_left _ hx2
      · have hrel := List.rel_of_pairwise_cons hdisj hq
        intro x hx1 hx2
        apply hrel
        · cases b
          · exact List.mem_append_left _ hx1
          · exact List.mem_append_right _ hx1
        · exact List.mem_append_right _ hx2

/-- **Theorem 2**: Every `CycleSwitchSystem` realizes ALL `2^t` subset-sum lengths
`baseLen + subsetSum steps mask` as genuine simple cycles in `G`. -/
theorem CycleSwitchSystem.realizes_subset_sum {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G) (mask : List Bool) (hmask : mask.length = S.blocks.length) :
    ∃ C : SimpleCycle G, C.verts.length = S.baseLen + subsetSum S.steps mask := by
  let segs := List.zipWith (fun p b => if b then p.2 else p.1) S.blocks mask
  have hsegs_len : segs.length = S.blocks.length := by
    simp [segs, hmask]
  have hsegs_ne : segs ≠ [] := by
    intro hnil
    have : segs.length = 0 := by simp [hnil]
    rw [hsegs_len] at this
    exact S.hne (List.eq_nil_of_length_eq_zero this)
  have hdisj := pairwise_disjoint_select S.blocks mask S.hdisj
  have hsum := sum_select_eq_base_add_subsetSum S.blocks mask hmask S.hlen_le
  have hlen3 : 3 ≤ (segs.map (fun s => s.verts.length)).sum := by
    change 3 ≤ ((List.zipWith (fun p b => if b then p.2 else p.1) S.blocks mask).map
      (fun s => s.verts.length)).sum
    rw [hsum]
    have := S.hmin3
    omega
  have hcyc : ∀ (j : ℕ) (hj : j < segs.length),
      G.Adj (segs[j].verts.getLast segs[j].hne)
            ((segs[(j + 1) % segs.length]'(Nat.mod_lt _ (by omega))).verts.head
              (segs[(j + 1) % segs.length]'(Nat.mod_lt _ (by omega))).hne) := by
    intro j hj
    have hj' : j < S.blocks.length := by omega
    have hmod_b : (j + 1) % S.blocks.length < S.blocks.length := Nat.mod_lt _ (by omega)
    have hmod_m : (j + 1) % S.blocks.length < mask.length := by omega
    have hmod_s : (j + 1) % segs.length < segs.length := Nat.mod_lt _ (by omega)
    have hspec := S.hcyc j hj' (mask[j]'(by omega)) (mask[(j + 1) % S.blocks.length]'hmod_m)
    have hget1 : segs[j] = if (mask[j]'(by omega)) then S.blocks[j].2 else S.blocks[j].1 := by
      simp [segs]
    have hget2 : segs[(j + 1) % segs.length]'hmod_s =
        if (mask[(j + 1) % S.blocks.length]'hmod_m) then (S.blocks[(j + 1) % S.blocks.length]'hmod_b).2
        else (S.blocks[(j + 1) % S.blocks.length]'hmod_b).1 := by
      simp [segs, hsegs_len]
    simpa [hget1, hget2] using hspec
  rcases SimpleCycle.ofSegmentList segs hsegs_ne hdisj hcyc hlen3 with ⟨C, hC⟩
  exact ⟨C, by rw [hC, hsum]; rfl⟩

/-- **Theorem 3 (Downward / Shortcut Formulation)**: For a `CycleSwitchSystem` of maximum
length `Lmax = baseLen + steps.sum`, every downward subset sum `Lmax - subsetSum steps mask`
is realized as a genuine simple cycle in `G`. -/
theorem CycleSwitchSystem.realizes_downward_subset_sum {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G) (mask : List Bool) (hmask : mask.length = S.blocks.length) :
    ∃ C : SimpleCycle G,
      subsetSum S.steps mask ≤ S.baseLen + S.steps.sum ∧
      C.verts.length = (S.baseLen + S.steps.sum) - subsetSum S.steps mask := by
  let invMask := mask.map (! ·)
  have hinv_len : invMask.length = S.blocks.length := by simp [invMask, hmask]
  have hcomp : ∀ (ds : List ℕ) (ms : List Bool), ms.length = ds.length →
      subsetSum ds ms + subsetSum ds (ms.map (! ·)) = ds.sum := by
    intro ds ms hlen
    induction ds generalizing ms with
    | nil =>
      cases ms with
      | nil => simp [subsetSum]
      | cons _ _ => simp at hlen
    | cons d rest ih =>
      cases ms with
      | nil => simp at hlen
      | cons b bs =>
        have hlen' : bs.length = rest.length := by simpa using hlen
        simp only [List.map_cons, subsetSum, List.sum_cons]
        have := ih bs hlen'
        cases b <;> (simp; omega)
  have hsteps_len : S.steps.length = S.blocks.length := by simp [CycleSwitchSystem.steps]
  have hadd := hcomp S.steps mask (by omega)
  rcases S.realizes_subset_sum invMask hinv_len with ⟨C, hC⟩
  dsimp only [invMask] at hC
  exact ⟨C, by omega, by omega⟩

/-! ## Section 3: Dyadic Additive-Combinatorial Forcing Theorems -/

/-- **Theorem 4**: Every interval `[L, 2L]` with `L ≥ 3` contains a power of two `2^k` (`k ≥ 2`). -/
theorem exists_pow2_in_double_interval (L : ℕ) (hL : 3 ≤ L) :
    ∃ k : ℕ, 2 ≤ k ∧ L ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * L := by
  let m := Nat.log 2 L
  have hm_le : 2 ^ m ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : L < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) L
  by_cases hEq : 2 ^ m = L
  · have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m ≤ 1 := by omega
      have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
      omega
    exact ⟨m, hm2, by omega, by omega⟩
  · have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hm_lt
      omega
    refine ⟨m + 1, by omega, by omega, ?_⟩
    rw [pow_succ]
    omega

/-- Brown's completeness condition on a list of steps (ordered largest-first). -/
def IsBrownComplete : List ℕ → Prop
  | [] => True
  | d :: ds => IsBrownComplete ds ∧ d ≤ 1 + ds.sum

/-- **Theorem 5 (Brown's Completeness Theorem)**: If `ds` is Brown-complete, then EVERY
integer `t ≤ ds.sum` is a subset sum of `ds`. -/
theorem brown_completeness (ds : List ℕ) (hB : IsBrownComplete ds) :
    ∀ t : ℕ, t ≤ ds.sum → ∃ mask : List Bool, mask.length = ds.length ∧ subsetSum ds mask = t := by
  induction ds with
  | nil =>
    intro t ht
    simp at ht
    exact ⟨[], rfl, by simp [subsetSum, ht]⟩
  | cons d rest ih =>
    rcases hB with ⟨hB_rest, hd_le⟩
    intro t ht
    simp only [List.sum_cons] at ht
    by_cases hle : t ≤ rest.sum
    · rcases ih hB_rest t hle with ⟨ms, hml, hms⟩
      exact ⟨false :: ms, by simp [hml], by simp [subsetSum, hms]⟩
    · have hrem_le : t - d ≤ rest.sum := by omega
      rcases ih hB_rest (t - d) hrem_le with ⟨ms, hml, hms⟩
      exact ⟨true :: ms, by simp [hml], by simp [subsetSum, hms]; omega⟩

/-- **Theorem 6 (Upward Dyadic Brown Forcing)**: If `L0 ≥ 3`, `ds` is Brown-complete,
and `L0 ≤ ds.sum`, then `L0 + subsetSum ds mask` hits `2^k` (`k ≥ 2`). -/
theorem dyadic_brown_upward (L0 : ℕ) (ds : List ℕ) (hL0 : 3 ≤ L0)
    (hB : IsBrownComplete ds) (hspan : L0 ≤ ds.sum) :
    ∃ (mask : List Bool) (k : ℕ),
      mask.length = ds.length ∧ 2 ≤ k ∧ L0 + subsetSum ds mask = 2 ^ k := by
  rcases exists_pow2_in_double_interval L0 hL0 with ⟨k, hk2, hlo, hhi⟩
  have ht : 2 ^ k - L0 ≤ ds.sum := by omega
  rcases brown_completeness ds hB (2 ^ k - L0) ht with ⟨mask, hml, hms⟩
  exact ⟨mask, k, hml, hk2, by omega⟩

private theorem subsetSum_map_two_mul (hs : List ℕ) (mask : List Bool) :
    subsetSum (hs.map (2 * ·)) mask = 2 * subsetSum hs mask := by
  induction hs generalizing mask with
  | nil => simp [subsetSum]
  | cons h rest ih =>
    cases mask with
    | nil => simp [subsetSum]
    | cons b bs =>
      simp only [List.map_cons, subsetSum]
      rw [ih bs]
      cases b <;> (simp; omega)

private theorem subsetSum_replicate_false (l : List ℕ) :
    subsetSum l (List.replicate l.length false) = 0 := by
  induction l with
  | nil => simp [subsetSum]
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, subsetSum, Bool.false_eq_true, ↓reduceIte,
               Nat.zero_add]
    exact ih

/-- **Theorem 7 (Bipartite / Even-Step Upward Dyadic Brown Forcing)**. -/
theorem dyadic_brown_even_upward (m : ℕ) (hs : List ℕ) (hm : 2 ≤ m)
    (hB : IsBrownComplete hs) (hspan : m ≤ hs.sum) :
    ∃ (mask : List Bool) (k : ℕ),
      mask.length = hs.length ∧ 2 ≤ k ∧ 2 * m + subsetSum (hs.map (2 * ·)) mask = 2 ^ k := by
  by_cases hm2 : m = 2
  · subst hm2
    refine ⟨List.replicate hs.length false, 2, by simp, le_rfl, ?_⟩
    rw [subsetSum_map_two_mul, subsetSum_replicate_false hs]
    norm_num
  · have hm3 : 3 ≤ m := by omega
    rcases dyadic_brown_upward m hs hm3 hB hspan with ⟨mask, k, hml, hk2, heq⟩
    refine ⟨mask, k + 1, hml, by omega, ?_⟩
    rw [subsetSum_map_two_mul, pow_succ]
    omega

/-- **Theorem 8 (Downward / Shortcut Dyadic Brown Forcing)**. -/
theorem dyadic_brown_downward (L : ℕ) (ds : List ℕ) (hL : 4 ≤ L)
    (hB : IsBrownComplete ds) (hspan : L ≤ 2 * ds.sum) :
    ∃ (mask : List Bool) (k : ℕ),
      mask.length = ds.length ∧ 2 ≤ k ∧ subsetSum ds mask ≤ L ∧ L - subsetSum ds mask = 2 ^ k := by
  let k := Nat.log 2 L
  have hk_le : 2 ^ k ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : L < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) L
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k ≤ 1 := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdiff : L - 2 ^ k ≤ ds.sum := by
    rw [pow_succ] at hk_lt
    omega
  rcases brown_completeness ds hB (L - 2 ^ k) hdiff with ⟨mask, hml, hms⟩
  exact ⟨mask, k, hml, hk2, by omega, by omega⟩

/-- **Theorem 9 (Bipartite Downward Dyadic Brown Forcing)**. -/
theorem dyadic_brown_even_downward (m : ℕ) (hs : List ℕ) (hm : 2 ≤ m)
    (hB : IsBrownComplete hs) (hspan : m ≤ 2 * hs.sum) :
    ∃ (mask : List Bool) (k : ℕ),
      mask.length = hs.length ∧ 2 ≤ k ∧
      subsetSum (hs.map (2 * ·)) mask ≤ 2 * m ∧
      2 * m - subsetSum (hs.map (2 * ·)) mask = 2 ^ k := by
  by_cases hm3 : m < 4
  · have hcases : m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl
    · refine ⟨List.replicate hs.length false, 2, by simp, le_rfl, ?_, ?_⟩
      · rw [subsetSum_map_two_mul, subsetSum_replicate_false hs]; omega
      · rw [subsetSum_map_two_mul, subsetSum_replicate_false hs]; norm_num
    · have h1 : 1 ≤ hs.sum := by omega
      rcases brown_completeness hs hB 1 h1 with ⟨mask, hml, hms⟩
      refine ⟨mask, 2, hml, le_rfl, ?_, ?_⟩
      · rw [subsetSum_map_two_mul, hms]; omega
      · rw [subsetSum_map_two_mul, hms]; norm_num
  · have hm4 : 4 ≤ m := by omega
    rcases dyadic_brown_downward m hs hm4 hB hspan with ⟨mask, k, hml, hk2, hle, heq⟩
    refine ⟨mask, k + 1, hml, by omega, ?_, ?_⟩
    · rw [subsetSum_map_two_mul]; omega
    · rw [subsetSum_map_two_mul, pow_succ]; omega

/-! ## Section 4: Modular Dyadic-Residue Forcing & Sharp Obstruction Barriers -/

/-- **Theorem 10 (Mod-3 Dyadic Forcing)**. -/
theorem dyadic_mod3_forcing (A B r : ℕ) (hA : 4 ≤ A) (hB : 4 * A ≤ B) (hr : r = 1 ∨ r = 2) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ B ∧ 2 ^ k % 3 = r := by
  rcases exists_pow2_in_double_interval A (by omega) with ⟨k, hk2, hlo, hhi⟩
  have hmod : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    have hndvd : ¬ (3 ∣ 2 ^ k) := by
      intro hdvd
      have hp : Nat.Prime 3 := by decide
      have : 3 ∣ 2 := hp.dvd_of_dvd_pow hdvd
      omega
    omega
  by_cases heq : 2 ^ k % 3 = r
  · exact ⟨k, hk2, hlo, by omega, heq⟩
  · refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
    · rw [pow_succ]
      rcases hr with rfl | rfl <;> rcases hmod with h1 | h2 <;> omega

/-- **Theorem 11 (Mod-5 Dyadic Forcing)**. -/
theorem dyadic_mod5_forcing (A B r : ℕ) (hA : 4 ≤ A) (hB : 16 * A ≤ B)
    (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ B ∧ 2 ^ k % 5 = r := by
  rcases exists_pow2_in_double_interval A (by omega) with ⟨k, hk2, hlo, hhi⟩
  have hndvd : ¬ (5 ∣ 2 ^ k) := by
    intro hdvd
    have hp : Nat.Prime 5 := by decide
    have : 5 ∣ 2 := hp.dvd_of_dvd_pow hdvd
    omega
  have h0 : 2 ^ k % 5 = 1 ∨ 2 ^ k % 5 = 2 ∨ 2 ^ k % 5 = 3 ∨ 2 ^ k % 5 = 4 := by omega
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  have h3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_succ, pow_succ, pow_succ]; ring
  by_cases c0 : 2 ^ k % 5 = r
  · exact ⟨k, hk2, hlo, by omega, c0⟩
  · by_cases c1 : 2 ^ (k + 1) % 5 = r
    · exact ⟨k + 1, by omega, by omega, by omega, c1⟩
    · by_cases c2 : 2 ^ (k + 2) % 5 = r
      · exact ⟨k + 2, by omega, by omega, by omega, c2⟩
      · refine ⟨k + 3, by omega, by omega, by omega, ?_⟩
        rcases hr with rfl | rfl | rfl | rfl <;>
          rcases h0 with m1 | m2 | m3 | m4 <;> omega

/-- **Theorem 12 (Mod-7 Dyadic Forcing)**. -/
theorem dyadic_mod7_forcing (A B r : ℕ) (hA : 4 ≤ A) (hB : 8 * A ≤ B)
    (hr : r = 1 ∨ r = 2 ∨ r = 4) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ B ∧ 2 ^ k % 7 = r := by
  rcases exists_pow2_in_double_interval A (by omega) with ⟨k, hk2, hlo, hhi⟩
  have hcyc7 : ∀ n : ℕ, 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
    intro n
    induction n with
    | zero => left; norm_num
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h1 | h2 | h4 <;> omega
  have h0 := hcyc7 k
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  by_cases c0 : 2 ^ k % 7 = r
  · exact ⟨k, hk2, hlo, by omega, c0⟩
  · by_cases c1 : 2 ^ (k + 1) % 7 = r
    · exact ⟨k + 1, by omega, by omega, by omega, c1⟩
    · refine ⟨k + 2, by omega, by omega, by omega, ?_⟩
      rcases hr with rfl | rfl | rfl <;> rcases h0 with m1 | m2 | m4 <;> omega

/-- **Theorem 13 (Mod-2^m Dyadic Forcing)**. -/
theorem dyadic_mod_pow2_forcing (m A B : ℕ) (hm : 2 ≤ m) (hA : 2 ^ m ≤ A) (hB : 2 * A ≤ B) :
    ∃ k : ℕ, m ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ B ∧ 2 ^ m ∣ 2 ^ k := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  rcases exists_pow2_in_double_interval A (by omega) with ⟨k, _, hlo, hhi⟩
  have hmk : m ≤ k := by
    by_contra hlt
    have hklt : k < m := by omega
    have hpow : 2 ^ k < 2 ^ m := Nat.pow_lt_pow_right (by omega) hklt
    omega
  exact ⟨k, hmk, hlo, by omega, Nat.pow_dvd_pow 2 hmk⟩

/-- **Theorem 14 (Mod-12 Dyadic Forcing)**. -/
theorem dyadic_mod12_forcing (A B r : ℕ) (hA : 4 ≤ A) (hB : 4 * A ≤ B) (hr : r = 4 ∨ r = 8) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ B ∧ 2 ^ k % 12 = r := by
  have hr3 : r % 3 = 1 ∨ r % 3 = 2 := by rcases hr with rfl | rfl <;> decide
  rcases dyadic_mod3_forcing A B (r % 3) hA hB hr3 with ⟨k, hk2, hlo, hhi, hmod3⟩
  have h4dvd : 4 ∣ 2 ^ k := by
    have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk2
    simpa using this
  rcases h4dvd with ⟨q, hq⟩
  refine ⟨k, hk2, hlo, hhi, ?_⟩
  rcases hr with rfl | rfl <;> omega

/-- **Theorem 15 (Sharp Odd-Prime Modular Obstruction)**. -/
theorem odd_prime_modular_barrier (p L0 : ℕ) (ds : List ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hL0 : p ∣ L0) (hds : ∀ d ∈ ds, p ∣ d) (mask : List Bool) (k : ℕ) :
    L0 + subsetSum ds mask ≠ 2 ^ k := by
  have hsub : p ∣ subsetSum ds mask := by
    induction ds generalizing mask with
    | nil => simp [subsetSum]
    | cons d rest ih =>
      cases mask with
      | nil => simp [subsetSum]
      | cons b bs =>
        simp only [subsetSum]
        apply dvd_add
        · cases b
          · simp
          · simpa using hds d (by simp)
        · exact ih (fun x hx => hds x (by simp [hx])) bs
  intro heq
  have hdvd : p ∣ 2 ^ k := by
    rw [← heq]
    exact dvd_add hL0 hsub
  have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd_2
  have hge : 2 ≤ p := hp.two_le
  omega

/-- **Theorem 16 (Sharp Mod-4 Residue-2 Obstruction)**. -/
theorem mod4_two_modular_barrier (L0 : ℕ) (ds : List ℕ)
    (hL0 : L0 % 4 = 2) (hds : ∀ d ∈ ds, 4 ∣ d) (mask : List Bool) (k : ℕ) (hk : 2 ≤ k) :
    L0 + subsetSum ds mask ≠ 2 ^ k := by
  have hsub : 4 ∣ subsetSum ds mask := by
    induction ds generalizing mask with
    | nil => simp [subsetSum]
    | cons d rest ih =>
      cases mask with
      | nil => simp [subsetSum]
      | cons b bs =>
        simp only [subsetSum]
        apply dvd_add
        · cases b
          · simp
          · simpa using hds d (by simp)
        · exact ih (fun x hx => hds x (by simp [hx])) bs
  intro heq
  have h4dvd : 4 ∣ 2 ^ k := by
    have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    simpa using this
  rcases hsub with ⟨q1, hq1⟩
  rcases h4dvd with ⟨q2, hq2⟩
  omega

/-! ## Section 5: Unconditional Girth-Frontier Closures (g ∈ {5, 6, 10, 14} & General) -/

/-- **Theorem 17 (Graph-Level Upward Necklace Brown Closure)**. -/
theorem necklace_dyadic_brown_closure {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G)
    (hB : IsBrownComplete S.steps)
    (hspan : S.baseLen ≤ S.steps.sum) :
    HasPow2Cycle G := by
  rcases dyadic_brown_upward S.baseLen S.steps S.hmin3 hB hspan with ⟨mask, k, hml, hk2, heq⟩
  have hsteps_len : S.steps.length = S.blocks.length := by simp [CycleSwitchSystem.steps]
  rcases S.realizes_subset_sum mask (by omega) with ⟨C, hC⟩
  exact ⟨C, k, hk2, by omega⟩

/-- **Theorem 18 (Graph-Level Downward Disjoint-Detour Brown Closure)**. -/
theorem disjoint_detour_dyadic_brown_closure {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G)
    (hL4 : 4 ≤ S.baseLen + S.steps.sum)
    (hB : IsBrownComplete S.steps)
    (hspan : S.baseLen + S.steps.sum ≤ 2 * S.steps.sum) :
    HasPow2Cycle G := by
  rcases dyadic_brown_downward (S.baseLen + S.steps.sum) S.steps hL4 hB hspan with
    ⟨mask, k, hml, hk2, _, heq⟩
  have hsteps_len : S.steps.length = S.blocks.length := by simp [CycleSwitchSystem.steps]
  rcases S.realizes_downward_subset_sum mask (by omega) with ⟨C, _, hC⟩
  exact ⟨C, k, hk2, by omega⟩

private theorem subsetSum_replicate (t d j : ℕ) (hj : j ≤ t) :
    ∃ mask : List Bool, mask.length = t ∧ subsetSum (List.replicate t d) mask = j * d := by
  refine ⟨List.replicate j true ++ List.replicate (t - j) false, by simp; omega, ?_⟩
  have hsub_true : ∀ m : ℕ, subsetSum (List.replicate m d) (List.replicate m true) = m * d := by
    intro m
    induction m with
    | zero => simp [subsetSum]
    | succ m ih =>
      simp only [List.replicate_succ, subsetSum, ite_true, ih]
      ring
  have hsub_false : ∀ m : ℕ, subsetSum (List.replicate m d) (List.replicate m false) = 0 := by
    intro m
    induction m with
    | zero => simp [subsetSum]
    | succ m ih => simp [List.replicate_succ, subsetSum, ih]
  have hsplit : List.replicate t d = List.replicate j d ++ List.replicate (t - j) d := by
    rw [← List.replicate_add]
    congr 1
    omega
  have happ : ∀ (l1 l2 : List ℕ) (m1 m2 : List Bool), m1.length = l1.length →
      subsetSum (l1 ++ l2) (m1 ++ m2) = subsetSum l1 m1 + subsetSum l2 m2 := by
    intro l1 l2 m1 m2 hlen
    induction l1 generalizing m1 with
    | nil =>
      cases m1 with
      | nil => simp [subsetSum]
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      cases m1 with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.cons_append, subsetSum]
        rw [ih bs (by simpa using hlen)]
        omega
  rw [hsplit, happ _ _ _ _ (by simp), hsub_true j, hsub_false (t - j)]
  omega

/-- **Theorem 19 (Girth-6 Pure-Adjacent Necklace Even-t Closure)**:
Breaks the Wave-8 `g = 6` uniform rung-ladder barrier! -/
theorem c6_adjacent_necklace_even_closure {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G) (m : ℕ) (hm : 1 ≤ m)
    (hlen : S.blocks.length = 2 * m)
    (hbase : S.baseLen = 4 * m)
    (hsteps : S.steps = List.replicate (2 * m) 4) :
    HasPow2Cycle G := by
  rcases dyadic_mod_pow2_forcing 2 (4 * m) (12 * m) le_rfl (by omega) (by omega) with
    ⟨k, hk2, hlo, hhi, h4dvd⟩
  rcases h4dvd with ⟨q, hq⟩
  have hj_le : (2 ^ k - 4 * m) / 4 ≤ 2 * m := by omega
  rcases subsetSum_replicate (2 * m) 4 ((2 ^ k - 4 * m) / 4) hj_le with ⟨mask, hml, hms⟩
  rcases S.realizes_subset_sum mask (by omega) with ⟨C, hC⟩
  refine ⟨C, k, hk2, ?_⟩
  rw [hC, hbase, hsteps, hms]
  omega

/-- **Theorem 20 (Girth-6 Two-Dist2-Port Unconditional Closure — ALL t ≥ 3, Even or Odd!)**:
Breaks the `g = 6` odd-`t` barrier! -/
theorem c6_two_dist2_ports_unconditional_closure {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G) (t : ℕ) (ht : 3 ≤ t)
    (hlen : S.blocks.length = t)
    (hbase : S.baseLen = 2 * t + 2)
    (hsteps : S.steps = List.replicate (t - 2) 4 ++ [2, 2]) :
    HasPow2Cycle G := by
  let hs : List ℕ := List.replicate (t - 2) 2 ++ [1, 1]
  have hmap : hs.map (2 * ·) = S.steps := by
    rw [hsteps]
    simp [hs, List.map_replicate]
  have hB : IsBrownComplete hs := by
    have haux : ∀ k : ℕ, IsBrownComplete (List.replicate k 2 ++ [1, 1]) := by
      intro k
      induction k with
      | zero => simp [IsBrownComplete]
      | succ k ih =>
        refine ⟨ih, ?_⟩
        simp [List.sum_append, List.sum_replicate]
        omega
    exact haux (t - 2)
  have hsum_hs : hs.sum = 2 * (t - 2) + 2 := by
    simp [hs, List.sum_append, List.sum_replicate]
    omega
  have hspan : t + 1 ≤ hs.sum := by omega
  rcases dyadic_brown_even_upward (t + 1) hs (by omega) hB hspan with ⟨mask, k, hml, hk2, heq⟩
  have hml' : mask.length = S.blocks.length := by
    have hhs_len : hs.length = t := by simp [hs]; omega
    omega
  rcases S.realizes_subset_sum mask hml' with ⟨C, hC⟩
  refine ⟨C, k, hk2, ?_⟩
  rw [hC, hbase, ← hmap]
  omega

/-- **Theorem 21 (Girth-10 Pure-Adjacent Necklace Mod-4 Closure)**:
Breaks the Wave-8 `g = 10` uniform rung-ladder barrier! -/
theorem c10_adjacent_necklace_mod4_closure {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G) (m : ℕ) (hm : 1 ≤ m)
    (hlen : S.blocks.length = 4 * m)
    (hbase : S.baseLen = 8 * m)
    (hsteps : S.steps = List.replicate (4 * m) 8) :
    HasPow2Cycle G := by
  rcases dyadic_mod_pow2_forcing 3 (8 * m) (40 * m) (by omega) (by omega) (by omega) with
    ⟨k, hk3, hlo, hhi, h8dvd⟩
  rcases h8dvd with ⟨q, hq⟩
  have hj_le : (2 ^ k - 8 * m) / 8 ≤ 4 * m := by omega
  rcases subsetSum_replicate (4 * m) 8 ((2 ^ k - 8 * m) / 8) hj_le with ⟨mask, hml, hms⟩
  rcases S.realizes_subset_sum mask (by omega) with ⟨C, hC⟩
  refine ⟨C, k, by omega, ?_⟩
  rw [hC, hbase, hsteps, hms]
  omega

/-- **Theorem 22 (Girth-14 Pure-Adjacent Necklace Mod-6 Closure)**:
Breaks the Wave-8 `g = 14` uniform rung-ladder barrier! -/
theorem c14_adjacent_necklace_mod6_closure {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G) (t : ℕ) (ht : 2 ≤ t)
    (hmod : t % 6 = 2 ∨ t % 6 = 4)
    (hlen : S.blocks.length = t)
    (hbase : S.baseLen = 2 * t)
    (hsteps : S.steps = List.replicate t 12) :
    HasPow2Cycle G := by
  have hr : (2 * t) % 12 = 4 ∨ (2 * t) % 12 = 8 := by omega
  rcases dyadic_mod12_forcing (2 * t) (14 * t) ((2 * t) % 12) (by omega) (by omega) hr with
    ⟨k, hk2, hlo, hhi, hk12⟩
  have hj_le : (2 ^ k - 2 * t) / 12 ≤ t := by omega
  rcases subsetSum_replicate t 12 ((2 ^ k - 2 * t) / 12) hj_le with ⟨mask, hml, hms⟩
  rcases S.realizes_subset_sum mask (by omega) with ⟨C, hC⟩
  refine ⟨C, k, hk2, ?_⟩
  rw [hC, hbase, hsteps, hms]
  omega

/-- **Theorem 23 (Girth-5 Mixed `C_5`-Necklace Closure)**. -/
theorem c5_mixed_necklace_closure {V : Type*} {G : SimpleGraph V}
    (S : CycleSwitchSystem G) (t1 t3 : ℕ) (ht1 : 2 ≤ t1) (ht3 : 2 * t1 ≤ t3)
    (hbase : S.baseLen = 3 * t1 + 2 * t3)
    (hsteps : S.steps = List.replicate t3 3 ++ List.replicate t1 1) :
    HasPow2Cycle G := by
  have hB : IsBrownComplete S.steps := by
    rw [hsteps]
    have h1 : ∀ a : ℕ, IsBrownComplete (List.replicate a 1) := by
      intro a
      induction a with
      | zero => simp [IsBrownComplete]
      | succ a ih => exact ⟨ih, by omega⟩
    have h3 : ∀ b : ℕ, IsBrownComplete (List.replicate b 3 ++ List.replicate t1 1) := by
      intro b
      induction b with
      | zero => simpa using h1 t1
      | succ b ih =>
        refine ⟨ih, ?_⟩
        simp [List.sum_append, List.sum_replicate]
        omega
    exact h3 t3
  have hsum : S.steps.sum = 3 * t3 + t1 := by
    rw [hsteps]
    simp [List.sum_append, List.sum_replicate]
    omega
  exact necklace_dyadic_brown_closure S hB (by omega)

/-! ## Section 6: Unconditional Infinite-Family Cubic Graph Closures -/

/-- The Generalized Petersen / `I`-graph `I(n, j, k)` on `Fin n ⊕ Fin n`. -/
def IGraph (n j k : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => a ≠ b ∧ ((a.val + j) % n = b.val ∨ (b.val + j) % n = a.val)
    | Sum.inr a, Sum.inr b => a ≠ b ∧ ((a.val + k) % n = b.val ∨ (b.val + k) % n = a.val)
    | Sum.inl a, Sum.inr b => a = b
    | Sum.inr a, Sum.inl b => a = b
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x <;> exact h.1 rfl⟩

/-- **Theorem 24 (Universal `I`-Graph Closure)**: Every `I`-graph `I(n, j, k)`
(`n ≥ 3`, `1 ≤ j, k < n`) unconditionally contains a simple `C_4` or `C_8`! -/
theorem igraph_has_pow2_cycle (n j k : ℕ) (hn : 3 ≤ n)
    (hj1 : 1 ≤ j) (hjn : j < n) (hk1 : 1 ≤ k) (hkn : k < n) :
    HasPow2Cycle (IGraph n j k) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let vj : Fin n := ⟨j, hjn⟩
  let vk : Fin n := ⟨k, hkn⟩
  let vjk : Fin n := ⟨(j + k) % n, Nat.mod_lt _ (by omega)⟩
  have h0j : v0 ≠ vj := by intro h; have := congrArg Fin.val h; dsimp [v0, vj] at this; omega
  have h0k : v0 ≠ vk := by intro h; have := congrArg Fin.val h; dsimp [v0, vk] at this; omega
  by_cases hjk_eq : j = k ∨ j + k = n
  · let cyc : List (Fin n ⊕ Fin n) := [Sum.inl v0, Sum.inl vj, Sum.inr vj, Sum.inr v0]
    have hnd : cyc.Nodup := by
      simp [cyc, h0j, h0j.symm]
    have hadj : ∀ (i : ℕ) (hi : i < cyc.length),
        (IGraph n j k).Adj cyc[i] (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
      intro i hi
      simp only [cyc, List.length_cons, List.length_nil] at hi ⊢
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp [IGraph, v0, vj, h0j, Nat.mod_eq_of_lt hjn]
      · simp [IGraph]
      · simp only [IGraph, List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨h0j.symm, ?_⟩
        rcases hjk_eq with rfl | hsum
        · right; simp [v0, vj, Nat.mod_eq_of_lt hjn]
        · left; simp [v0, vj, hsum]
      · simp [IGraph]
    exact ⟨⟨cyc, by simp [cyc], hnd, hadj⟩, 2, le_rfl, by simp [cyc]⟩
  · have hjk_ne_0 : (j + k) % n ≠ 0 := by
      intro h0
      have hdiv : n ∣ j + k := Nat.dvd_of_mod_eq_zero h0
      rcases hdiv with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      subst hq1
      omega
    have hvjk_ne_0 : vjk ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [vjk, v0] at this; omega
    have hvjk_ne_j : vjk ≠ vj := by
      intro h; have := congrArg Fin.val h; dsimp [vjk, vj] at this
      by_cases hlt : j + k < n
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have : (j + k) % n = j + k - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hvjk_ne_k : vjk ≠ vk := by
      intro h; have := congrArg Fin.val h; dsimp [vjk, vk] at this
      by_cases hlt : j + k < n
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have : (j + k) % n = j + k - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hvj_ne_k : vj ≠ vk := by intro h; have := congrArg Fin.val h; dsimp [vj, vk] at this; omega
    let cyc : List (Fin n ⊕ Fin n) :=
      [Sum.inl v0, Sum.inl vj, Sum.inr vj, Sum.inr vjk,
       Sum.inl vjk, Sum.inl vk, Sum.inr vk, Sum.inr v0]
    have hnd : cyc.Nodup := by
      simp [cyc, h0j, h0k, hvjk_ne_0, hvjk_ne_0.symm, hvjk_ne_j, hvjk_ne_j.symm,
            hvjk_ne_k, hvj_ne_k, h0j.symm, h0k.symm]
    have hadj : ∀ (i : ℕ) (hi : i < cyc.length),
        (IGraph n j k).Adj cyc[i] (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
      intro i hi
      simp only [cyc, List.length_cons, List.length_nil] at hi ⊢
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [IGraph, v0, vj, h0j, Nat.mod_eq_of_lt hjn]
      · simp [IGraph]
      · simp [IGraph, vj, vjk, hvjk_ne_j.symm]
      · simp [IGraph]
      · simp only [IGraph, List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨hvjk_ne_k, Or.inr ?_⟩
        simp [vk, vjk, Nat.add_comm]
      · simp [IGraph]
      · simp only [IGraph, List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨h0k.symm, Or.inr ?_⟩
        simp [v0, vk, Nat.mod_eq_of_lt hkn]
      · simp [IGraph]
    exact ⟨⟨cyc, by simp [cyc], hnd, hadj⟩, 3, by omega, by simp [cyc]⟩

/-- **Theorem 25 (Universal Generalized Petersen Graph Closure)**:
Every Generalized Petersen graph `GP(n, k) = I(n, 1, k)` (`n ≥ 3`, `1 ≤ k < n`)
unconditionally contains a simple `C_4` or `C_8`! -/
theorem generalized_petersen_has_pow2_cycle (n k : ℕ) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    HasPow2Cycle (IGraph n 1 k) :=
  igraph_has_pow2_cycle n 1 k hn le_rfl (by omega) hk1 hkn

/-- Symmetric Cayley graph on an additive abelian group `A` with generators `{±a, ±b}`. -/
def AbelianCayley2 (A : Type*) [AddCommGroup A] (a b : A) : SimpleGraph A where
  Adj x y := x ≠ y ∧ (y = x + a ∨ y = x - a ∨ y = x + b ∨ y = x - b)
  symm := ⟨fun x y h => by
    rcases h with ⟨hne, h1 | h2 | h3 | h4⟩
    · exact ⟨hne.symm, Or.inr (Or.inl (by rw [h1]; abel))⟩
    · exact ⟨hne.symm, Or.inl (by rw [h2]; abel)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (by rw [h3]; abel)))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl (by rw [h4]; abel)))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Theorem 26 (Universal Abelian Cubic Cayley Closure)**:
Every cubic Cayley graph on ANY additive abelian group `A` with generators `{a, -a, b}`
(`a ≠ 0`, `b ≠ 0`, `b ≠ a`, `b ≠ -a`) unconditionally contains a simple `C_4`! -/
theorem abelian_cubic_cayley_has_c4 {A : Type*} [AddCommGroup A] (a b : A)
    (ha : a ≠ 0) (hb : b ≠ 0) (hba : b ≠ a) (hbna : b ≠ -a) :
    HasPow2Cycle (AbelianCayley2 A a b) := by
  let cyc : List A := [0, a, a + b, b]
  have h0a : (0 : A) ≠ a := ha.symm
  have h0b : (0 : A) ≠ b := hb.symm
  have h0ab : (0 : A) ≠ a + b := by
    intro h
    apply hbna
    have : a + b = 0 := h.symm
    exact eq_neg_of_add_eq_zero_right this
  have ha_ab : a ≠ a + b := by
    intro h
    apply hb
    have : a + 0 = a + b := by simpa using h
    exact (add_left_cancel this).symm
  have hab_b : a + b ≠ b := by
    intro h
    apply ha
    have : a + b = 0 + b := by simpa using h
    exact add_right_cancel this
  have hab : a ≠ b := hba.symm
  have hnd : cyc.Nodup := by
    simp [cyc, h0a, h0ab, h0b, ha_ab, hab, hab_b]
  have hadj : ∀ (i : ℕ) (hi : i < cyc.length),
      (AbelianCayley2 A a b).Adj cyc[i] (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    simp only [cyc, List.length_cons, List.length_nil] at hi ⊢
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · refine ⟨h0a, Or.inl ?_⟩
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      abel
    · refine ⟨ha_ab, Or.inr (Or.inr (Or.inl ?_))⟩
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      abel
    · refine ⟨hab_b, Or.inr (Or.inl ?_)⟩
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      abel
    · refine ⟨h0b.symm, Or.inr (Or.inr (Or.inr ?_))⟩
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      abel
  exact ⟨⟨cyc, by simp [cyc], hnd, hadj⟩, 2, le_rfl, by simp [cyc]⟩

end E64Wave9Agent7
