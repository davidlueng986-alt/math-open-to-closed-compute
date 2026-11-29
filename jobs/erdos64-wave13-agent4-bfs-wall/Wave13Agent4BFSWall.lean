import Mathlib

open scoped BigOperators
open Finset

namespace E64Wave13Agent4

/-!
# Wave 13 Agent 4: Unbounded-n BFS Collision Wall, Control-System Barrier, and Krivelevich DFS Pivot

This module formalizes four wall-narrowing unbounded-`n` results for Erdős Problem #64
(Target II-A/B — Final Mile 2B) in Lean 4.36.0 with standard axioms only:

1. **Control-System Barrier (`subdiv3_*`)**:
   For ANY cubic `c`-edge-expander `H` (`0 < c ≤ 1`, arbitrary unbounded `m → ∞`), its
   2-subdivision `subdiv3 H` (on `n = 4m` vertices) has `Δ ≤ 3`, is a uniform `(c/5)`-edge-expander
   (hence satisfies all hypotheses of Wave 12 Agent 3's `cubic_expander_linear_bfs_peak_collision`,
   `expander_diameter_le`, and `expander_robust_short_path_avoiding`), yet EVERY simple cycle in
   `subdiv3 H` has length divisible by 3, so `¬ HasPower (subdiv3 H)`.
   This formally proves that `IsEdgeExpander G c` + `Δ(G) ≤ 3` + linear BFS peak collision excess
   CANNOT imply `HasPower G` without exploiting `δ(G) ≥ 3` to break modulo-3 periodicity.

2. **High-Girth Single-Edge BFS Window Obstruction (`bfs_fundamental_cycle_window_miss_pow2`)**:
   Whenever `2^k < g` and `2*r + 2 < 2^(k+1)` (`2 ≤ k`), no integer in `[g, 2r + 2]` is a
   power of 2, formalizing why single-edge fundamental BFS cycles at peak layer `r*` (even
   averaged over all `n` roots) miss every `2^k` in high-girth Ramanujan expanders and in the
   Tutte 12-cage (`n = 126, g = 12, r* = 5`).

3. **Orthogonal Pivot — Krivelevich DFS Linear Simple Path (`expander_linear_simple_path`,
   `cubic_expander_linear_simple_path`)**:
   Breaks out of the `O(log n)` BFS fundamental-cycle window by proving unconditionally for
   arbitrary unbounded `n ≥ 2` that every `c`-edge-expander (`c > 0`, `Δ ≤ d`) contains a
   simple path `p` with `c * (n / 2) ≤ d * (p.length + 1)`.

4. **Cubic External-Port Density (`cubic_expander_cycle_external_ports_ge`,
   `cubic_chordless_cycle_all_external_ports`)**:
   Exploits `δ(G) = 3` (which FAILS in `subdiv3 H`): every cycle of length `L ≤ n/2` in a cubic
   `c`-expander has at least `c * L` external-port vertices, and every chordless cycle in a cubic
   graph has an external neighbor at ALL `L` vertices (breaking `subdiv3 H`'s mod-3 port spacing).
-/

/-- Erdős–Gyárfás property: existence of a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPower {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v) (k : ℕ), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k

/-- Ordered edge boundary count `e(S, V \ S)` of a vertex set `S`. -/
noncomputable def edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, by classical exact if G.Adj u v then 1 else 0

/-- Uniform `c`-edge-expander predicate: `e(S, V \ S) ≥ c |S|` for all `1 ≤ |S| ≤ n/2`. -/
def IsEdgeExpander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → 2 * S.card ≤ Fintype.card V →
    c * (S.card : ℝ) ≤ (edgeCut G S : ℝ)

/-! ## Section 1: Control-System Barrier (`subdiv3 H`) -/

section Subdiv3Barrier

/-- Directed edges of `H`, used as the two subdivision vertices per undirected edge of `H`. -/
abbrev DirEdge {V : Type*} (H : SimpleGraph V) := { e : V × V // H.Adj e.1 e.2 }

/-- Reverse a directed edge of `H`. -/
def DirEdge.rev {V : Type*} {H : SimpleGraph V} (e : DirEdge H) : DirEdge H :=
  ⟨(e.1.2, e.1.1), (H.adj_comm _ _).mp e.2⟩

lemma DirEdge.rev_rev {V : Type*} {H : SimpleGraph V} (e : DirEdge H) :
    e.rev.rev = e := by
  cases e with
  | mk p hp => cases p; rfl

lemma DirEdge.rev_ne {V : Type*} {H : SimpleGraph V} (e : DirEdge H) :
    e.rev ≠ e := by
  intro h
  have h1 : e.1.2 = e.1.1 := congrArg (fun x => x.1.1) h
  exact H.ne_of_adj e.2 h1.symm

/-- Vertex set of the 2-subdivision `H^(3)`: original vertices plus one vertex per directed edge. -/
abbrev SubdivV {V : Type*} (H : SimpleGraph V) := V ⊕ DirEdge H

/-- The 2-subdivision `H^(3)` replacing every edge `{u, v}` of `H` by `u - (u,v) - (v,u) - v`. -/
def subdiv3 {V : Type*} (H : SimpleGraph V) : SimpleGraph (SubdivV H) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr e => e.1.1 = u
    | Sum.inr e, Sum.inl u => e.1.1 = u
    | Sum.inr e₁, Sum.inr e₂ => e₂ = e₁.rev
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    · exact h
    · exact h
    · subst h; exact (DirEdge.rev_rev _).symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl u => exact h
    | inr e => exact DirEdge.rev_ne e h.symm⟩

/-- Non-backtracking predicate for walks. -/
def NoBacktrack {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α}, G.Walk a b → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | _, _, .cons (u := a) _ (.cons (v := c) h₂ w) => a ≠ c ∧ NoBacktrack (.cons h₂ w)

lemma noBacktrack_of_isTrail {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α} {w : G.Walk a b}, w.IsTrail → NoBacktrack w
  | _, _, .nil, _ => trivial
  | _, _, .cons _ .nil, _ => trivial
  | _, _, .cons (u := a) (v := b) h₁ (.cons (v := c) h₂ w), ht => by
    have hnd : (SimpleGraph.Walk.cons h₁ (.cons h₂ w)).edges.Nodup := ht.edges_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
    refine ⟨?_, noBacktrack_of_isTrail (ht.of_cons)⟩
    intro hac
    subst hac
    apply hnd.1
    left
    exact Sym2.eq_swap

/-- Every non-backtracking walk between two original vertices in `subdiv3 H` has length `0 mod 3`. -/
lemma subdiv3_walk_inl_length_dvd_three {V : Type*} (H : SimpleGraph V) :
    ∀ {u v : V} (w : (subdiv3 H).Walk (Sum.inl u) (Sum.inl v)),
      NoBacktrack w → 3 ∣ w.length := by
  intro u v w
  induction hlen : w.length using Nat.strong_induction_on generalizing u v with
  | ind m ih =>
    intro hnb
    cases w with
    | nil => exact ⟨0, rfl⟩
    | cons h₁ w₁ =>
      rename_i y
      cases y with
      | inl u' => exact False.elim h₁
      | inr e =>
        have he1 : e.1.1 = u := h₁
        cases w₁ with
        | cons h₂ w₂ =>
          rename_i z
          have hne1 : Sum.inl u ≠ z := hnb.1
          have hnb1 : NoBacktrack (SimpleGraph.Walk.cons h₂ w₂) := hnb.2
          cases z with
          | inl u'' =>
            have hu'' : e.1.1 = u'' := h₂
            exact False.elim (hne1 (by rw [← he1, hu'']))
          | inr e' =>
            have he' : e' = e.rev := h₂
            subst he'
            cases w₂ with
            | cons h₃ w₃ =>
              rename_i t
              have hne2 : Sum.inr e ≠ t := hnb1.1
              have hnb2 : NoBacktrack (SimpleGraph.Walk.cons h₃ w₃) := hnb1.2
              cases t with
              | inr e'' =>
                have he'' : e'' = e.rev.rev := h₃
                rw [DirEdge.rev_rev] at he''
                exact False.elim (hne2 (by rw [he'']))
              | inl uNext =>
                have hnb3 : NoBacktrack w₃ := by
                  cases w₃ with
                  | nil => trivial
                  | cons _ _ => exact hnb2.2
                have hlt : w₃.length < m := by
                  simp only [SimpleGraph.Walk.length_cons] at hlen
                  omega
                rcases ih w₃.length hlt w₃ rfl hnb3 with ⟨q, hq⟩
                refine ⟨q + 1, ?_⟩
                simp only [SimpleGraph.Walk.length_cons]
                omega

/-- Every cycle in `subdiv3 H` contains at least one original vertex `Sum.inl u`. -/
lemma subdiv3_cycle_visits_inl {V : Type*} (H : SimpleGraph V) {x : SubdivV H}
    (p : (subdiv3 H).Walk x x) (hp : p.IsCycle) :
    ∃ u : V, Sum.inl u ∈ p.support := by
  cases x with
  | inl u => exact ⟨u, SimpleGraph.Walk.start_mem_support p⟩
  | inr e =>
    have hnb : NoBacktrack p := noBacktrack_of_isTrail hp.isTrail
    have hge : 3 ≤ p.length := hp.three_le_length
    cases p with
    | nil => simp at hge
    | cons h₁ w₁ =>
      rename_i y
      cases y with
      | inl u =>
        refine ⟨u, ?_⟩
        simp [SimpleGraph.Walk.support_cons]
      | inr e' =>
        cases w₁ with
        | nil => simp at hge
        | cons h₂ w₂ =>
          rename_i z
          have hne : Sum.inr e ≠ z := hnb.1
          have he' : e' = e.rev := h₁
          subst he'
          cases z with
          | inl u =>
            refine ⟨u, ?_⟩
            simp [SimpleGraph.Walk.support_cons]
          | inr e'' =>
            have he'' : e'' = e.rev.rev := h₂
            rw [DirEdge.rev_rev] at he''
            exact False.elim (hne (by rw [he'']))

/-- Every simple cycle in `subdiv3 H` has length divisible by 3. -/
theorem subdiv3_cycle_length_dvd_three {V : Type*} (H : SimpleGraph V) {x : SubdivV H}
    (p : (subdiv3 H).Walk x x) (hp : p.IsCycle) :
    3 ∣ p.length := by
  classical
  rcases subdiv3_cycle_visits_inl H p hp with ⟨u, hmem⟩
  let p' := p.rotate (Sum.inl u) hmem
  have hp' : p'.IsCycle := hp.rotate hmem
  have hdvd : 3 ∣ p'.length :=
    subdiv3_walk_inl_length_dvd_three H p' (noBacktrack_of_isTrail hp'.isTrail)
  simpa [p', SimpleGraph.Walk.length_rotate] using hdvd

/-- No 2-subdivision `subdiv3 H` ever contains a `2^k`-cycle (`k ≥ 2`), for arbitrary unbounded `n`. -/
theorem subdiv3_not_hasPower {V : Type*} (H : SimpleGraph V) :
    ¬ HasPower (subdiv3 H) := by
  rintro ⟨x, p, k, _, hp, hlen⟩
  have hdvd : 3 ∣ 2 ^ k := by
    rw [← hlen]
    exact subdiv3_cycle_length_dvd_three H p hp
  have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
  have h3le : 3 ∣ 1 := by
    have hgcd := Nat.dvd_gcd (dvd_refl 3) hdvd
    rwa [hcop.gcd_eq_one] at hgcd
  omega

/-- Maximum degree of `subdiv3 H` is at most 3 whenever `Δ(H) ≤ 3`. -/
theorem subdiv3_degree_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel (subdiv3 H).Adj]
    (hdeg : ∀ v : V, H.degree v ≤ 3) :
    ∀ x : SubdivV H, (subdiv3 H).degree x ≤ 3 := by
  intro x
  cases x with
  | inl u =>
    have hcard : ((subdiv3 H).neighborFinset (Sum.inl u)).card ≤ (H.neighborFinset u).card := by
      let f : SubdivV H → V := fun y =>
        match y with
        | Sum.inl w => w
        | Sum.inr e => e.1.2
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
        cases y with
        | inl _ => exact False.elim hy
        | inr e =>
          simp only [f]
          have he : e.1.1 = u := hy
          rw [← he]
          exact e.2
      · intro y₁ hy₁ y₂ hy₂ hfeq
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        cases y₁ with
        | inl _ => exact False.elim hy₁
        | inr e₁ =>
          cases y₂ with
          | inl _ => exact False.elim hy₂
          | inr e₂ =>
            have h1 : e₁.1.1 = u := hy₁
            have h2 : e₂.1.1 = u := hy₂
            have h3 : e₁.1.2 = e₂.1.2 := hfeq
            congr 1
            apply Subtype.ext
            exact Prod.ext (by rw [h1, h2]) h3
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard.trans (hdeg u)
  | inr e =>
    have hsub : (subdiv3 H).neighborFinset (Sum.inr e) ⊆ {Sum.inl e.1.1, Sum.inr e.rev} := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | inl u =>
        have hu : e.1.1 = u := hy
        subst hu
        simp
      | inr e' =>
        have he' : e' = e.rev := hy
        subst he'
        simp
    have hle : ((subdiv3 H).neighborFinset (Sum.inr e)).card ≤ ({Sum.inl e.1.1, Sum.inr e.rev} : Finset (SubdivV H)).card :=
      Finset.card_le_card hsub
    have htwo : ({Sum.inl e.1.1, Sum.inr e.rev} : Finset (SubdivV H)).card ≤ 2 := Finset.card_le_two
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega

/-- Edge-cut symmetry: `edgeCut G Sᶜ = edgeCut G S`. -/
lemma edgeCut_compl {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) :
    edgeCut G Sᶜ = edgeCut G S := by
  classical
  unfold edgeCut
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · simp [h, (G.adj_comm _ _).mp h]
  · have h' : ¬ G.Adj v u := fun hvu => h ((G.adj_comm _ _).mp hvu)
    simp [h, h']

/-- Per-directed-edge contribution to `edgeCut (subdiv3 H) S`. -/
noncomputable def dirCutContrib {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset (SubdivV H)) (e : DirEdge H) : ℕ :=
  by classical
     exact (if (Sum.inl e.1.1 ∈ S ∧ Sum.inr e ∉ S) ∨ (Sum.inr e ∈ S ∧ Sum.inl e.1.1 ∉ S) then 1 else 0) +
           (if Sum.inr e ∈ S ∧ Sum.inr e.rev ∉ S then 1 else 0)

/-- Exact decomposition of `edgeCut (subdiv3 H) S` across all directed edges `e : DirEdge H`. -/
lemma subdiv3_edgeCut_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset (SubdivV H)) :
    edgeCut (subdiv3 H) S = ∑ e : DirEdge H, dirCutContrib H S e := by
  classical
  have hEdge :
      edgeCut (subdiv3 H) S =
      ∑ x : SubdivV H, ∑ y : SubdivV H,
        if x ∈ S ∧ y ∉ S ∧ (subdiv3 H).Adj x y then 1 else 0 := by
    unfold edgeCut
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Sᶜ)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hy' : y ∉ S := Finset.mem_compl.mp hy
        simp [hx, hy']
      · intro y _ hyc
        have hyS : y ∈ S := by
          by_contra h
          exact hyc (Finset.mem_compl.mpr h)
        simp [hyS]
    · intro x _ hxS
      simp [hxS]
  rw [hEdge]
  rw [Fintype.sum_sum_type]
  have hL :
      (∑ u : V, ∑ y : SubdivV H, if Sum.inl u ∈ S ∧ y ∉ S ∧ (subdiv3 H).Adj (Sum.inl u) y then 1 else 0) =
      ∑ e : DirEdge H, if Sum.inl e.1.1 ∈ S ∧ Sum.inr e ∉ S then 1 else 0 := by
    simp only [Fintype.sum_sum_type, subdiv3, and_false, ↓reduceIte, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e.1.1]
    · simp
    · intro u _ hne
      simp [hne.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR :
      (∑ e : DirEdge H, ∑ y : SubdivV H, if Sum.inr e ∈ S ∧ y ∉ S ∧ (subdiv3 H).Adj (Sum.inr e) y then 1 else 0) =
      (∑ e : DirEdge H, if Sum.inr e ∈ S ∧ Sum.inl e.1.1 ∉ S then 1 else 0) +
      (∑ e : DirEdge H, if Sum.inr e ∈ S ∧ Sum.inr e.rev ∉ S then 1 else 0) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single e.1.1]
      · simp [subdiv3]
      · intro u _ hne
        simp [subdiv3, hne.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single e.rev]
      · simp [subdiv3]
      · intro e' _ hne
        simp [subdiv3, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  unfold dirCutContrib
  rw [Finset.sum_add_distrib]
  have hcomb :
      (∑ e : DirEdge H, if Sum.inl e.1.1 ∈ S ∧ Sum.inr e ∉ S then 1 else 0) +
      (∑ e : DirEdge H, if Sum.inr e ∈ S ∧ Sum.inl e.1.1 ∉ S then 1 else 0) =
      ∑ e : DirEdge H, if (Sum.inl e.1.1 ∈ S ∧ Sum.inr e ∉ S) ∨ (Sum.inr e ∈ S ∧ Sum.inl e.1.1 ∉ S) then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : Sum.inl e.1.1 ∈ S <;> by_cases h2 : Sum.inr e ∈ S <;> simp [h1, h2]
  omega

/-- Lifting the base edge cut: `edgeCut H A ≤ edgeCut (subdiv3 H) S`. -/
lemma subdiv3_edgeCut_ge_base {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset (SubdivV H)) :
    edgeCut H (Finset.univ.filter (fun u : V => Sum.inl u ∈ S)) ≤ edgeCut (subdiv3 H) S := by
  classical
  let A : Finset V := Finset.univ.filter (fun u : V => Sum.inl u ∈ S)
  let E_cross : Finset (DirEdge H) := Finset.univ.filter (fun e : DirEdge H => e.1.1 ∈ A ∧ e.1.2 ∉ A)
  let E_back : Finset (DirEdge H) := Finset.univ.filter (fun e : DirEdge H => e.1.1 ∉ A ∧ e.1.2 ∈ A)
  have hcard : edgeCut H A = E_cross.card := by
    have h1 : edgeCut H A =
        ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2)).card := by
      unfold edgeCut
      rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_subset (Finset.subset_univ Aᶜ)]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hv' : v ∉ A := Finset.mem_compl.mp hv
          simp [hu, hv']
        · intro v _ hvc
          have hvA : v ∈ A := by
            by_contra h
            exact hvc (Finset.mem_compl.mpr h)
          simp [hvA]
      · intro u _ huA
        simp [huA]
    rw [h1]
    refine Finset.card_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.2.2⟩) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, hp'.2.1⟩
    · intro p₁ _ p₂ _ h
      exact congrArg Subtype.val h
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1, he'.2, e.2⟩, rfl⟩
  rw [hcard, subdiv3_edgeCut_eq_sum]
  have hdisj : Disjoint E_cross E_back := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_filter.mp he2).2.1 (Finset.mem_filter.mp he1).2.1
  have hsum_sub :
      (∑ e ∈ E_cross, dirCutContrib H S e) + (∑ e ∈ E_back, dirCutContrib H S e) ≤
      ∑ e : DirEdge H, dirCutContrib H S e := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hrev_sum :
      ∑ e ∈ E_back, dirCutContrib H S e = ∑ e ∈ E_cross, dirCutContrib H S e.rev := by
    refine Finset.sum_bij (fun e _ => e.rev) ?_ ?_ ?_ ?_
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2, he'.1⟩
    · intro e₁ _ e₂ _ h
      have := congrArg DirEdge.rev h
      simpa [DirEdge.rev_rev] using this
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      exact ⟨e.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2, he'.1⟩, DirEdge.rev_rev e⟩
    · intro e _
      rw [DirEdge.rev_rev]
  have hpair : E_cross.card ≤ ∑ e ∈ E_cross, (dirCutContrib H S e + dirCutContrib H S e.rev) := by
    calc
      E_cross.card = ∑ _e ∈ E_cross, 1 := by simp
      _ ≤ ∑ e ∈ E_cross, (dirCutContrib H S e + dirCutContrib H S e.rev) := by
        refine Finset.sum_le_sum fun e he => ?_
        have he' := (Finset.mem_filter.mp he).2
        have huS : Sum.inl e.1.1 ∈ S := (Finset.mem_filter.mp he'.1).2
        have hvS : Sum.inl e.1.2 ∉ S := fun hv => he'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        have hrev_fst : e.rev.1.1 = e.1.2 := rfl
        have hrev_rev : e.rev.rev = e := DirEdge.rev_rev e
        unfold dirCutContrib
        rw [hrev_fst, hrev_rev]
        by_cases h1 : Sum.inr e ∈ S
        · by_cases h2 : Sum.inr e.rev ∈ S
          · simp [huS, hvS, h1, h2]
          · simp [huS, hvS, h1, h2]
        · by_cases h2 : Sum.inr e.rev ∈ S
          · simp [huS, hvS, h1, h2]
          · simp [huS, hvS, h1, h2]
  rw [Finset.sum_add_distrib, ← hrev_sum] at hpair
  omega

/-- Subdivision-vertex excess bound: `|B| ≤ 3|A| + edgeCut (subdiv3 H) S`. -/
lemma subdiv3_subdiv_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v : V, H.degree v ≤ 3) (S : Finset (SubdivV H)) :
    (Finset.univ.filter (fun e : DirEdge H => Sum.inr e ∈ S)).card ≤
      3 * (Finset.univ.filter (fun u : V => Sum.inl u ∈ S)).card + edgeCut (subdiv3 H) S := by
  classical
  let A : Finset V := Finset.univ.filter (fun u : V => Sum.inl u ∈ S)
  let B : Finset (DirEdge H) := Finset.univ.filter (fun e : DirEdge H => Sum.inr e ∈ S)
  let B_in : Finset (DirEdge H) := B.filter (fun e => e.1.1 ∈ A)
  let B_out : Finset (DirEdge H) := B.filter (fun e => e.1.1 ∉ A)
  have hsplit : B.card = B_in.card + B_out.card := by
    have hdisj : Disjoint B_in B_out := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : B_in ∪ B_out = B := by
      ext e
      simp only [B_in, B_out, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hBin : B_in.card ≤ 3 * A.card := by
    have hle1 : B_in.card ≤ (Finset.univ.filter (fun p : V × V => p.1 ∈ A ∧ H.Adj p.1 p.2)).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, B_in, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he.2, e.2⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
    have hle2 : (Finset.univ.filter (fun p : V × V => p.1 ∈ A ∧ H.Adj p.1 p.2)).card ≤ 3 * A.card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      have hsumA :
          (∑ x : V, ∑ y : V, if x ∈ A ∧ H.Adj x y then 1 else 0) =
          ∑ u ∈ A, ∑ v : V, if H.Adj u v then 1 else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
          simp [hu]
        · intro u _ huA
          simp [huA]
      rw [hsumA]
      calc
        ∑ u ∈ A, ∑ v : V, (if H.Adj u v then 1 else 0)
            = ∑ u ∈ A, H.degree u := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
        _ ≤ ∑ _u ∈ A, 3 := Finset.sum_le_sum fun u _ => hdeg u
        _ = 3 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact hle1.trans hle2
  have hBout : B_out.card ≤ edgeCut (subdiv3 H) S := by
    rw [subdiv3_edgeCut_eq_sum]
    calc
      B_out.card = ∑ _e ∈ B_out, 1 := by simp
      _ ≤ ∑ e ∈ B_out, dirCutContrib H S e := by
        refine Finset.sum_le_sum fun e he => ?_
        have he1 := (Finset.mem_filter.mp he).1
        have he2 := (Finset.mem_filter.mp he).2
        have hre : Sum.inr e ∈ S := (Finset.mem_filter.mp he1).2
        have huS : Sum.inl e.1.1 ∉ S := fun hu => he2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        unfold dirCutContrib
        simp [hre, huS]
      _ ≤ ∑ e : DirEdge H, dirCutContrib H S e :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  dsimp only [A, B] at hsplit hBin hBout
  omega

/-- Control-System Barrier Theorem: for every cubic `c`-edge-expander `H` (`0 < c ≤ 1`,
arbitrary unbounded `n`), the 2-subdivision `subdiv3 H` is a uniform `(c / 5)`-edge-expander
with `Δ ≤ 3` and ZERO `2^k`-cycles. -/
theorem subdiv3_isEdgeExpander {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdeg : ∀ v : V, H.degree v ≤ 3)
    (hexp : IsEdgeExpander H c) :
    IsEdgeExpander (subdiv3 H) (c / 5) := by
  classical
  have hAux : ∀ T : Finset (SubdivV H),
      2 * (Finset.univ.filter (fun u : V => Sum.inl u ∈ T)).card ≤ Fintype.card V →
      (c / 5) * (T.card : ℝ) ≤ (edgeCut (subdiv3 H) T : ℝ) := by
    intro T hHalfA
    let A : Finset V := Finset.univ.filter (fun u : V => Sum.inl u ∈ T)
    let B : Finset (DirEdge H) := Finset.univ.filter (fun e : DirEdge H => Sum.inr e ∈ T)
    have hTcard : T.card = A.card + B.card := by
      let T_L : Finset (SubdivV H) := T.filter (fun x => match x with | Sum.inl _ => True | Sum.inr _ => False)
      let T_R : Finset (SubdivV H) := T.filter (fun x => match x with | Sum.inl _ => False | Sum.inr _ => True)
      have hdisj : Disjoint T_L T_R := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        cases x <;> simp [T_L, T_R] at hx1 hx2
      have hunion : T_L ∪ T_R = T := by
        ext x; cases x <;> simp [T_L, T_R]
      have hL : T_L.card = A.card := by
        refine Finset.card_bij (fun x _ => match x with | Sum.inl u => u | Sum.inr e => e.1.1) ?_ ?_ ?_
        · intro x hx
          cases x with
          | inl u =>
            simp only [T_L, Finset.mem_filter] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩
          | inr e => simp [T_L] at hx
        · intro x₁ hx₁ x₂ hx₂ h
          cases x₁ <;> cases x₂ <;> simp [T_L] at hx₁ hx₂ ⊢
          exact h
        · intro u hu
          refine ⟨Sum.inl u, ?_, rfl⟩
          simp only [T_L, Finset.mem_filter, and_true]
          exact (Finset.mem_filter.mp hu).2
      have hR : T_R.card = B.card := by
        refine Finset.card_bij (fun x hx => by
          cases x with
          | inl _ => exact False.elim (by simp [T_R] at hx)
          | inr e => exact e) ?_ ?_ ?_
        · intro x hx
          cases x with
          | inl _ => simp [T_R] at hx
          | inr e =>
            simp only [T_R, Finset.mem_filter] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩
        · intro x₁ hx₁ x₂ hx₂ h
          cases x₁ <;> cases x₂ <;> simp [T_R] at hx₁ hx₂ ⊢
          exact h
        · intro e he
          refine ⟨Sum.inr e, ?_, rfl⟩
          simp only [T_R, Finset.mem_filter, and_true]
          exact (Finset.mem_filter.mp he).2
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hL, hR]
    have hBase : c * (A.card : ℝ) ≤ (edgeCut (subdiv3 H) T : ℝ) := by
      by_cases hAne : A.Nonempty
      · have h1 := hexp A hAne hHalfA
        have h2 : (edgeCut H A : ℝ) ≤ (edgeCut (subdiv3 H) T : ℝ) := by
          exact_mod_cast subdiv3_edgeCut_ge_base H T
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        simp [hAne]
    have hSub : (B.card : ℝ) ≤ 3 * (A.card : ℝ) + (edgeCut (subdiv3 H) T : ℝ) := by
      exact_mod_cast subdiv3_subdiv_card_le H hdeg T
    have hTcardR : (T.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hTcard
    have hcut_nonneg : (0 : ℝ) ≤ (edgeCut (subdiv3 H) T : ℝ) := Nat.cast_nonneg _
    nlinarith
  intro S _ hHalfS
  let A : Finset V := Finset.univ.filter (fun u : V => Sum.inl u ∈ S)
  by_cases hA : 2 * A.card ≤ Fintype.card V
  · exact hAux S hA
  · have hAc_eq : (Finset.univ.filter (fun u : V => Sum.inl u ∈ Sᶜ)).card = Fintype.card V - A.card := by
      have h1 : Finset.univ.filter (fun u : V => Sum.inl u ∈ Sᶜ) = Aᶜ := by
        ext u; simp [A]
      rw [h1, Finset.card_compl]
    have hAc_half : 2 * (Finset.univ.filter (fun u : V => Sum.inl u ∈ Sᶜ)).card ≤ Fintype.card V := by
      rw [hAc_eq]; omega
    have hSc_ge : S.card ≤ Sᶜ.card := by
      rw [Finset.card_compl]; omega
    have h1 := hAux Sᶜ hAc_half
    rw [edgeCut_compl] at h1
    have hSc_geR : (S.card : ℝ) ≤ (Sᶜ.card : ℝ) := by exact_mod_cast hSc_ge
    nlinarith

end Subdiv3Barrier

/-! ## Section 2: High-Girth Single-Edge BFS Fundamental-Cycle Obstruction -/

section BFSWindowObstruction

/-- If `2^k < g` and `2*r + 2 < 2^(k+1)` (`2 ≤ k`), then NO length `ℓ ∈ [g, 2*r + 2]` is a
power of 2. This formally blocks single-edge BFS fundamental-cycle root-averaging in high-girth
Ramanujan expanders (`g ~ (4/3) log_2 n`, `r* ~ log_2 n`) and in the Tutte 12-cage (`g=12, r*=5`). -/
theorem bfs_fundamental_cycle_window_miss_pow2 (g r k : ℕ)
    (hlo : 2 ^ k < g) (hhi : 2 * r + 2 < 2 ^ (k + 1)) :
    ∀ ℓ : ℕ, g ≤ ℓ → ℓ ≤ 2 * r + 2 → ∀ m : ℕ, ℓ ≠ 2 ^ m := by
  intro ℓ h1 h2 m heq
  subst heq
  by_cases hmk : m ≤ k
  · have hpow : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hmk
    omega
  · have hpow : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end BFSWindowObstruction

/-! ## Section 3: Orthogonal Pivot — Krivelevich DFS Linear Simple Path (Unbounded `n`) -/

section KrivelevichDFS

/-- Predicate stating that consecutive vertices in a list are adjacent in `G`. -/
def IsPathList {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => G.Adj x y ∧ IsPathList G (y :: rest)

/-- Convert a non-empty duplicate-free `IsPathList` into a genuine `SimpleGraph.Walk.IsPath`. -/
lemma walk_of_pathList {V : Type*} (G : SimpleGraph V) :
    ∀ (u : V) (rest : List V), (u :: rest).Nodup → IsPathList G (u :: rest) →
      ∃ (v : V) (p : G.Walk u v), p.IsPath ∧ p.support = u :: rest ∧ p.length = rest.length := by
  intro u rest
  induction rest generalizing u with
  | nil =>
    intro _ _
    exact ⟨u, .nil, SimpleGraph.Walk.IsPath.nil, rfl, rfl⟩
  | cons y ys ih =>
    intro hnd hpl
    rw [List.nodup_cons] at hnd
    rcases ih y hnd.2 hpl.2 with ⟨v, p, hp, hsup, hlen⟩
    refine ⟨v, SimpleGraph.Walk.cons hpl.1 p, ?_, ?_, ?_⟩
    · refine SimpleGraph.Walk.IsPath.cons hp ?_
      rw [hsup]
      exact hnd.1
    · simp [SimpleGraph.Walk.support_cons, hsup]
    · simp [hlen]

/-- Valid DFS 3-set state `(A, P, U)` with `e(A, U) = 0` invariant. -/
structure DFSState {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  A : Finset V
  P : List V
  U : Finset V
  P_nodup : P.Nodup
  P_path : IsPathList G P
  disj_AP : Disjoint A P.toFinset
  disj_AU : Disjoint A U
  disj_PU : Disjoint P.toFinset U
  cover : A ∪ P.toFinset ∪ U = Finset.univ
  no_AU_edge : ∀ a ∈ A, ∀ u ∈ U, ¬ G.Adj a u

/-- Discrete IVT for Krivelevich DFS: starting from any valid state with `A.card ≤ target ≤ n`,
DFS reaches a valid state with `A.card = target`. -/
lemma dfs_reaches_target {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (target : ℕ) (htarget : target ≤ Fintype.card V) :
    ∀ (st : DFSState G), st.A.card ≤ target →
      ∃ st' : DFSState G, st'.A.card = target := by
  classical
  intro st
  induction hmeas : 2 * st.U.card + st.P.length using Nat.strong_induction_on generalizing st with
  | ind m ih =>
    intro hle
    by_cases heq : st.A.card = target
    · exact ⟨st, heq⟩
    · have hltA : st.A.card < target := by omega
      cases hP : st.P with
      | nil =>
        have hUne : st.U.Nonempty := by
          by_contra hUe
          rw [Finset.not_nonempty_iff_eq_empty] at hUe
          have hcov := st.cover
          rw [hP, hUe] at hcov
          simp only [List.toFinset_nil, Finset.union_empty] at hcov
          have hcard : st.A.card = Fintype.card V := by
            rw [hcov]; exact Finset.card_univ
          omega
        rcases hUne with ⟨x, hxU⟩
        let st1 : DFSState G :=
          { A := st.A
            P := [x]
            U := st.U.erase x
            P_nodup := List.nodup_singleton x
            P_path := trivial
            disj_AP := by
              rw [Finset.disjoint_right]
              intro z hz
              simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                Finset.notMem_empty, or_false] at hz
              subst hz
              exact Finset.disjoint_right.mp st.disj_AU hxU
            disj_AU := st.disj_AU.mono_right (Finset.erase_subset x st.U)
            disj_PU := by
              rw [Finset.disjoint_left]
              intro z hz
              simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                Finset.notMem_empty, or_false] at hz
              subst hz
              exact Finset.notMem_erase x st.U
            cover := by
              ext z
              have hz : z ∈ st.A ∪ st.P.toFinset ∪ st.U := by rw [st.cover]; exact Finset.mem_univ z
              rw [hP, List.toFinset_nil, Finset.union_empty] at hz
              simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                Finset.notMem_empty, or_false, Finset.mem_erase, Finset.mem_univ, iff_true]
              by_cases hzx : z = x
              · left; right; exact hzx
              · rcases Finset.mem_union.mp hz with hzA | hzU
                · left; left; exact hzA
                · right; exact ⟨hzx, hzU⟩
            no_AU_edge := fun a ha u hu => st.no_AU_edge a ha u (Finset.mem_of_mem_erase hu) }
        have hUpos : 0 < st.U.card := Finset.Nonempty.card_pos ⟨x, hxU⟩
        have hUer : (st.U.erase x).card = st.U.card - 1 := Finset.card_erase_of_mem hxU
        have hlt_m : 2 * st1.U.card + st1.P.length < m := by
          simp only [st1, List.length_singleton, hUer]
          rw [hP] at hmeas
          simp only [List.length_nil, add_zero] at hmeas
          omega
        exact ih (2 * st1.U.card + st1.P.length) hlt_m st1 rfl hle
      | cons x xs =>
        by_cases hEx : ∃ y ∈ st.U, G.Adj x y
        · rcases hEx with ⟨y, hyU, hxy⟩
          have hyP : y ∉ st.P := by
            intro hy
            exact Finset.disjoint_left.mp st.disj_PU (List.mem_toFinset.mpr hy) hyU
          let st1 : DFSState G :=
            { A := st.A
              P := y :: x :: xs
              U := st.U.erase y
              P_nodup := by
                rw [List.nodup_cons]
                refine ⟨?_, ?_⟩
                · rw [← hP]; exact hyP
                · rw [← hP]; exact st.P_nodup
              P_path := ⟨(G.adj_comm _ _).mp hxy, by rw [← hP]; exact st.P_path⟩
              disj_AP := by
                rw [List.toFinset_cons, Finset.disjoint_insert_right]
                refine ⟨Finset.disjoint_right.mp st.disj_AU hyU, ?_⟩
                rw [← hP]; exact st.disj_AP
              disj_AU := st.disj_AU.mono_right (Finset.erase_subset y st.U)
              disj_PU := by
                rw [List.toFinset_cons, Finset.disjoint_insert_left]
                refine ⟨Finset.notMem_erase y st.U, ?_⟩
                rw [← hP]; exact st.disj_PU.mono_right (Finset.erase_subset y st.U)
              cover := by
                ext z
                have hz : z ∈ st.A ∪ st.P.toFinset ∪ st.U := by rw [st.cover]; exact Finset.mem_univ z
                rw [hP] at hz
                simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                  Finset.mem_erase, Finset.mem_univ, iff_true] at hz ⊢
                by_cases hzy : z = y
                · left; right; left; exact hzy
                · tauto
              no_AU_edge := fun a ha u hu => st.no_AU_edge a ha u (Finset.mem_of_mem_erase hu) }
          have hUpos : 0 < st.U.card := Finset.Nonempty.card_pos ⟨y, hyU⟩
          have hUer : (st.U.erase y).card = st.U.card - 1 := Finset.card_erase_of_mem hyU
          have hlt_m : 2 * st1.U.card + st1.P.length < m := by
            simp only [st1, List.length_cons, hUer]
            rw [hP] at hmeas
            simp only [List.length_cons] at hmeas
            omega
          exact ih (2 * st1.U.card + st1.P.length) hlt_m st1 rfl hle
        · push Not at hEx
          have hnd_cons : (x :: xs).Nodup := by rw [← hP]; exact st.P_nodup
          rw [List.nodup_cons] at hnd_cons
          have hxA : x ∉ st.A := by
            have hxP : x ∈ st.P.toFinset := by rw [hP]; simp
            exact Finset.disjoint_right.mp st.disj_AP hxP
          have hxs_sub : xs.toFinset ⊆ st.P.toFinset := by
            rw [hP, List.toFinset_cons]; exact Finset.subset_insert x _
          let st1 : DFSState G :=
            { A := insert x st.A
              P := xs
              U := st.U
              P_nodup := hnd_cons.2
              P_path := by
                have hpp := st.P_path
                rw [hP] at hpp
                cases xs with
                | nil => trivial
                | cons z zs => exact hpp.2
              disj_AP := by
                rw [Finset.disjoint_insert_left]
                refine ⟨by simp [hnd_cons.1], st.disj_AP.mono_right hxs_sub⟩
              disj_AU := by
                rw [Finset.disjoint_insert_left]
                have hxP : x ∈ st.P.toFinset := by rw [hP]; simp
                exact ⟨Finset.disjoint_left.mp st.disj_PU hxP, st.disj_AU⟩
              disj_PU := st.disj_PU.mono_left hxs_sub
              cover := by
                ext z
                have hz : z ∈ st.A ∪ st.P.toFinset ∪ st.U := by rw [st.cover]; exact Finset.mem_univ z
                rw [hP, List.toFinset_cons] at hz
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true] at hz ⊢
                tauto
              no_AU_edge := by
                intro a ha u hu
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact hEx u hu
                · exact st.no_AU_edge a ha' u hu }
          have hlt_m : 2 * st1.U.card + st1.P.length < m := by
            simp only [st1]
            rw [hP] at hmeas
            simp only [List.length_cons] at hmeas
            omega
          have hle1 : st1.A.card ≤ target := by
            simp only [st1, Finset.card_insert_of_notMem hxA]
            omega
          exact ih (2 * st1.U.card + st1.P.length) hlt_m st1 rfl hle1

/-- Krivelevich's DFS Linear Simple Path Theorem (unbounded `n`):
Every `c`-edge-expander `G` (`c > 0`) on `n ≥ 2` vertices with `Δ(G) ≤ d` contains a simple path
`p` satisfying `c * (n / 2) ≤ d * (p.length + 1)`. -/
theorem expander_linear_simple_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hc : 0 < c) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c) (hn : 2 ≤ Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      c * ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (d : ℝ) * ((p.length + 1 : ℕ) : ℝ) := by
  classical
  let st0 : DFSState G :=
    { A := ∅
      P := []
      U := Finset.univ
      P_nodup := List.nodup_nil
      P_path := trivial
      disj_AP := Finset.disjoint_empty_left _
      disj_AU := Finset.disjoint_empty_left _
      disj_PU := by simp
      cover := by simp
      no_AU_edge := fun _ h => by simp at h }
  rcases dfs_reaches_target G (Fintype.card V / 2) (Nat.div_le_self _ 2) st0 (Nat.zero_le _) with
    ⟨st, hAcard⟩
  have hAne : st.A.Nonempty := Finset.card_pos.mp (by omega)
  have hAhalf : 2 * st.A.card ≤ Fintype.card V := by omega
  have hcut_lo : c * (st.A.card : ℝ) ≤ (edgeCut G st.A : ℝ) := hexp st.A hAne hAhalf
  have hcut_hi_nat : edgeCut G st.A ≤ d * st.P.toFinset.card := by
    have hcomm : edgeCut G st.A = ∑ v ∈ st.Aᶜ, ∑ u ∈ st.A, if G.Adj u v then 1 else 0 := by
      unfold edgeCut
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp
    rw [hcomm]
    have hsub :
        ∑ v ∈ st.Aᶜ, (∑ u ∈ st.A, if G.Adj u v then 1 else 0) =
        ∑ v ∈ st.P.toFinset, (∑ u ∈ st.A, if G.Adj u v then 1 else 0) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro v hv
        exact Finset.mem_compl.mpr (Finset.disjoint_right.mp st.disj_AP hv)
      · intro v hvAc hvP
        have hvU : v ∈ st.U := by
          have hz : v ∈ st.A ∪ st.P.toFinset ∪ st.U := by rw [st.cover]; exact Finset.mem_univ v
          simp only [Finset.mem_union] at hz
          have hvA : v ∉ st.A := Finset.mem_compl.mp hvAc
          tauto
        apply Finset.sum_eq_zero
        intro u huA
        simp [st.no_AU_edge u huA v hvU]
    rw [hsub]
    calc
      ∑ v ∈ st.P.toFinset, (∑ u ∈ st.A, if G.Adj u v then 1 else 0)
          ≤ ∑ _v ∈ st.P.toFinset, d := by
            refine Finset.sum_le_sum fun v _ => ?_
            have h1 : (∑ u ∈ st.A, if G.Adj u v then 1 else 0) ≤ (G.neighborFinset v).card := by
              rw [Finset.sum_boole, Nat.cast_id]
              refine Finset.card_le_card fun u hu => ?_
              simp only [Finset.mem_filter] at hu
              exact (SimpleGraph.mem_neighborFinset G v u).mpr ((G.adj_comm _ _).mp hu.2)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
            exact h1.trans (hdeg v)
      _ = d * st.P.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hPcard : st.P.toFinset.card = st.P.length := List.toFinset_card_of_nodup st.P_nodup
  have hcut_hi : (edgeCut G st.A : ℝ) ≤ (d : ℝ) * (st.P.length : ℝ) := by
    rw [hPcard] at hcut_hi_nat
    exact_mod_cast hcut_hi_nat
  have hPpos : 0 < st.P.length := by
    by_contra h0
    have hPe : st.P.length = 0 := by omega
    have hApos : (0 : ℝ) < (st.A.card : ℝ) := by
      exact_mod_cast (by omega : 0 < st.A.card)
    have hpos : (0 : ℝ) < c * (st.A.card : ℝ) := mul_pos hc hApos
    have hcut_zero : (edgeCut G st.A : ℝ) ≤ 0 := by
      rw [hPe] at hcut_hi
      simpa using hcut_hi
    linarith
  cases hPl : st.P with
  | nil => simp [hPl] at hPpos
  | cons u rest =>
    have hnd : (u :: rest).Nodup := by rw [← hPl]; exact st.P_nodup
    have hpl : IsPathList G (u :: rest) := by rw [← hPl]; exact st.P_path
    rcases walk_of_pathList G u rest hnd hpl with ⟨v, p, hp, _, hplen⟩
    refine ⟨u, v, p, hp, ?_⟩
    have hlen_eq : p.length + 1 = st.P.length := by rw [hPl, List.length_cons, hplen]
    rw [hlen_eq, ← hAcard]
    linarith

/-- Specialization of Krivelevich DFS to cubic `c`-edge-expanders (`d = 3`, unbounded `n`). -/
theorem cubic_expander_linear_simple_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (hc : 0 < c) (hdeg : ∀ v : V, G.degree v ≤ 3)
    (hexp : IsEdgeExpander G c) (hn : 2 ≤ Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      c * ((Fintype.card V / 2 : ℕ) : ℝ) ≤ 3 * ((p.length + 1 : ℕ) : ℝ) :=
  expander_linear_simple_path G 3 c hc hdeg hexp hn

end KrivelevichDFS

/-! ## Section 4: Cubic External-Port Density (Symmetry-Breaker vs `subdiv3 H`) -/

section CubicExternalPorts

/-- Every vertex on a cycle has at least 2 distinct neighbors inside the cycle's support. -/
lemma cycle_mem_two_neighbors_in_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v0 : V}
    (p : G.Walk v0 v0) (hp : p.IsCycle) :
    ∀ u ∈ p.support, 2 ≤ (G.neighborFinset u ∩ p.support.toFinset).card := by
  intro u hu
  let q := p.rotate u hu
  have hq : q.IsCycle := hp.rotate hu
  have hge : 3 ≤ q.length := hq.three_le_length
  have hsup_eq : q.support.toFinset = p.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact SimpleGraph.Walk.mem_support_rotate_iff p u hu
  rw [← hsup_eq]
  cases hq_eq : q with
  | nil => simp [hq_eq] at hge
  | cons h1 w1 =>
    rename_i a
    cases hqr_eq : q.reverse with
    | nil =>
      have : q.reverse.length = q.length := SimpleGraph.Walk.length_reverse q
      simp [hqr_eq] at this
      omega
    | cons h2 w2 =>
      rename_i b
      have ha_mem : a ∈ G.neighborFinset u ∩ q.support.toFinset := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        refine ⟨h1, ?_⟩
        rw [hq_eq, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w1)
      have hb_mem : b ∈ G.neighborFinset u ∩ q.support.toFinset := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
        refine ⟨h2, ?_⟩
        have hb_rev : b ∈ q.reverse.support := by
          rw [hqr_eq, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w2)
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hb_rev
        exact hb_rev
      have hab : a ≠ b := by
        intro heq
        subst heq
        have he_first : s(u, a) = q.edges.head (by
            intro hnil
            have hlen0 : q.edges.length = 0 := by simp [hnil]
            rw [SimpleGraph.Walk.length_edges] at hlen0
            omega) := by
          simp [hq_eq]
        have he_last : s(u, a) = q.edges.getLast (by
            intro hnil
            have hlen0 : q.edges.length = 0 := by simp [hnil]
            rw [SimpleGraph.Walk.length_edges] at hlen0
            omega) := by
          have hrev_edges : q.reverse.edges = q.edges.reverse := SimpleGraph.Walk.edges_reverse q
          have hhead_rev : q.reverse.edges.head (by rw [hqr_eq]; simp) = s(u, a) := by
            simp [hqr_eq]
          rw [← hhead_rev]
          simp [hrev_edges, List.head_reverse]
        have hlen_edges : 2 ≤ q.edges.length := by
          rw [SimpleGraph.Walk.length_edges]; omega
        have hed_nd : q.edges.Nodup := hq.edges_nodup
        cases he_list : q.edges with
        | nil => simp [he_list] at hlen_edges
        | cons e0 es =>
          cases es with
          | nil => simp [he_list] at hlen_edges
          | cons e1 es' =>
            rw [he_list, List.nodup_cons] at hed_nd
            have hlast_mem : (e0 :: e1 :: es').getLast (by simp) ∈ e1 :: es' :=
              List.getLast_mem (by simp)
            have hfirst_eq : e0 = s(u, a) := by
              have := he_first
              simp [he_list] at this
              exact this.symm
            have hlast_eq : (e0 :: e1 :: es').getLast (by simp) = s(u, a) := by
              have := he_last
              simp [he_list] at this
              exact this.symm
            rw [← hfirst_eq] at hlast_eq
            rw [hlast_eq] at hlast_mem
            exact hed_nd.1 hlast_mem
      have hpair : ({a, b} : Finset V) ⊆ G.neighborFinset u ∩ q.support.toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ha_mem
        · exact hb_mem
      have hcard2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
      rw [← hq_eq]
      calc
        2 = ({a, b} : Finset V).card := hcard2.symm
        _ ≤ (G.neighborFinset u ∩ q.support.toFinset).card := Finset.card_le_card hpair

/-- In a cubic `c`-edge-expander, every simple cycle `p` of length `L ≤ n/2` has at least `c * L`
external-port vertices (vertices with a neighbor outside `p.support`). -/
theorem cubic_expander_cycle_external_ports_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (hdeg : ∀ v : V, G.degree v ≤ 3)
    (hexp : IsEdgeExpander G c)
    {v0 : V} (p : G.Walk v0 v0) (hp : p.IsCycle)
    (hHalf : 2 * p.length ≤ Fintype.card V) :
    c * (p.length : ℝ) ≤
      ((p.support.toFinset.filter (fun u => ∃ w ∉ p.support.toFinset, G.Adj u w)).card : ℝ) := by
  classical
  let S := p.support.toFinset
  have hScard : S.card = p.length := by
    have htail : p.support.tail.Nodup := hp.support_nodup
    have hlen_tail : p.support.tail.length = p.length := by
      have := SimpleGraph.Walk.length_support p
      cases hsup : p.support with
      | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil p)
      | cons a as =>
        simp only [hsup, List.length_cons] at this
        simp [List.tail_cons]; omega
    have hset_eq : p.support.toFinset = p.support.tail.toFinset := by
      cases hsup : p.support with
      | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil p)
      | cons a as =>
        have ha_eq : a = v0 := by
          have := SimpleGraph.Walk.head_support p
          simp [hsup] at this
          exact this
        have hv0_last : v0 ∈ as := by
          have hge : 3 ≤ p.length := hp.three_le_length
          have hlen_as : as.length = p.length := by
            have := SimpleGraph.Walk.length_support p
            simp [hsup] at this; omega
          have has_ne : as ≠ [] := by intro h; simp [h] at hlen_as; omega
          have hlast := SimpleGraph.Walk.getLast_support p
          have hget : p.support.getLast (SimpleGraph.Walk.support_ne_nil p) = as.getLast has_ne := by
            simp [hsup, List.getLast_cons has_ne]
          rw [hget] at hlast
          rw [← hlast]
          exact List.getLast_mem has_ne
        ext x
        simp only [List.mem_toFinset, List.mem_cons, List.tail_cons]
        constructor
        · rintro (rfl | hx)
          · rwa [ha_eq]
          · exact hx
        · intro hx; exact Or.inr hx
    rw [show S = p.support.toFinset from rfl, hset_eq, List.toFinset_card_of_nodup htail, hlen_tail]
  have hSne : S.Nonempty := ⟨v0, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
  have hcut_lo : c * (S.card : ℝ) ≤ (edgeCut G S : ℝ) := hexp S hSne (by rw [hScard]; exact hHalf)
  have hcut_hi_nat : edgeCut G S ≤ (S.filter (fun u => ∃ w ∉ S, G.Adj u w)).card := by
    have hEq : edgeCut G S = ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card := by
      unfold edgeCut
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_boole (s := Sᶜ) (p := fun v => G.Adj u v)]
      have hcongr :
          (∑ v ∈ Sᶜ, by classical exact if G.Adj u v then 1 else 0) =
          (∑ v ∈ Sᶜ, if G.Adj u v then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun v _ => by simp
      rw [hcongr]
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hEq, Finset.card_filter]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases hEx : ∃ w ∉ S, G.Adj u w
    · simp only [hEx, ↓reduceIte]
      have hdeg_split :
          (G.neighborFinset u ∩ S).card + (G.neighborFinset u ∩ Sᶜ).card = G.degree u := by
        have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ Sᶜ) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
        rw [← Finset.card_union_of_disjoint hdisj]
        have hunion : (G.neighborFinset u ∩ S) ∪ (G.neighborFinset u ∩ Sᶜ) = G.neighborFinset u := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        rw [hunion, SimpleGraph.card_neighborFinset_eq_degree]
      have h2 : 2 ≤ (G.neighborFinset u ∩ S).card :=
        cycle_mem_two_neighbors_in_support G p hp u (List.mem_toFinset.mp hu)
      have h3 := hdeg u
      omega
    · simp only [hEx, ↓reduceIte]
      have hzero : G.neighborFinset u ∩ Sᶜ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl] at hw
        exact hEx ⟨w, hw.2, hw.1⟩
      rw [hzero, Finset.card_empty]
  have hcut_hi : (edgeCut G S : ℝ) ≤ ((S.filter (fun u => ∃ w ∉ S, G.Adj u w)).card : ℝ) := by
    exact_mod_cast hcut_hi_nat
  rw [hScard] at hcut_lo
  linarith

/-- In a cubic graph (`∀ v, G.degree v = 3`), every vertex on a chordless cycle (where each cycle
vertex has at most 2 neighbors in the cycle) has an external neighbor outside the cycle.
This breaks `subdiv3 H`'s mod-3 port spacing (where 2/3 of cycle vertices have degree 2). -/
theorem cubic_chordless_cycle_all_external_ports {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    {v0 : V} (p : G.Walk v0 v0)
    (hchordless : ∀ u ∈ p.support, (G.neighborFinset u ∩ p.support.toFinset).card ≤ 2) :
    ∀ u ∈ p.support, ∃ w ∉ p.support.toFinset, G.Adj u w := by
  intro u hu
  have hlt : (G.neighborFinset u ∩ p.support.toFinset).card < (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    have := hchordless u hu
    omega
  have hne : (G.neighborFinset u \ (G.neighborFinset u ∩ p.support.toFinset)).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub =>
      not_le_of_gt hlt (Finset.card_le_card hsub)
  rcases hne with ⟨w, hw⟩
  simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  exact ⟨w, fun hwS => hw.2 ⟨hw.1, hwS⟩, hw.1⟩

end CubicExternalPorts

#print axioms subdiv3_degree_le_three
#print axioms subdiv3_cycle_length_dvd_three
#print axioms subdiv3_not_hasPower
#print axioms subdiv3_isEdgeExpander
#print axioms bfs_fundamental_cycle_window_miss_pow2
#print axioms expander_linear_simple_path
#print axioms cubic_expander_linear_simple_path
#print axioms cubic_expander_cycle_external_ports_ge
#print axioms cubic_chordless_cycle_all_external_ports

end E64Wave13Agent4
