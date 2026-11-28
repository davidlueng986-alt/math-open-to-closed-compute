import Mathlib

namespace E64Wave10Agent6

open SimpleGraph

/-!
# Wave 10 Agent #6: Unconditional Unbounded-n General-Graph Closures for Erdős–Gyárfás (ERDOS-64)

Three genuinely new, 100% unconditional, unbounded-n general-graph (non-Cayley, zero `MinimalBad`)
closures formalized directly on `SimpleGraph V` in Lean 4.36.0 (`-DwarningAsError=true`,
zero unfinished proofs, zero unchecked decide, standard axioms only):

1. **Pillar 1 (Claw-Free `δ(G) ≥ 4` Unconditional Closure + `e ≤ 1` Bridge Extension)**
2. **Pillar 2 (Universal Line Graph `L(H)` Closure for ALL `δ(H) ≥ 3` Graphs)**
3. **Pillar 3 (Simplicial/Chordal & `P_4`-Free Cograph `δ(G) ≥ 3` Unconditional Closures)**
-/

/-- Power-of-two cycle length predicate (`L = 2^k` with `k ≥ 2`). -/
def IsPow2CycleLen (L : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ L = 2 ^ k

/-- A simple graph `G` contains a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ IsPow2CycleLen p.length

/-- A simple graph `G` contains a simple 4-cycle (`C_4`). -/
def HasC4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 4

/-- `G` is claw-free (`K_{1,3}`-free): no vertex has three pairwise non-adjacent neighbors. -/
def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c

/-- `G` is `P_4`-free (a cograph): no 4-vertex path `a-b-c-d` is induced. -/
def IsP4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj a c ∨ G.Adj a d ∨ G.Adj b d

/-- Vertex `v` is simplicial in `G`: its neighborhood is a clique. -/
def IsSimplicial {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b : V, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b

/-- The line graph `L(H)` on `H.edgeSet`: two distinct edges are adjacent iff they share a vertex. -/
def LineGraph {V : Type*} (H : SimpleGraph V) : SimpleGraph H.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨v, hv1, hv2⟩ := h.2; ⟨v, hv2, hv1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ## Part A: Dyadic Intervals & Cyclic Simple-Cycle Builder -/

/-- Theorem 1: Every dyadic interval `[A, 2A]` (`A ≥ 2`) contains `2^k` (`k ≥ 2`). -/
theorem exists_pow2_in_dyadic_interval (A : ℕ) (hA : 2 ≤ A) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * A := by
  induction A using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : n ≤ 4
    · exact ⟨2, le_rfl, h4, by omega⟩
    · have hhalf : 2 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨k, hk2, hlo, hhi⟩ := ih (n / 2) hlt hhalf
      have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      by_cases hge : n ≤ 2 ^ (k + 1)
      · exact ⟨k + 1, by omega, hge, by omega⟩
      · have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        exact ⟨k + 2, by omega, by omega, by omega⟩

/-- Theorem 2: Every strict dyadic interval `[A, 2A - 1]` (`A ≥ 3`) contains `2^k` (`k ≥ 2`). -/
theorem exists_pow2_in_strict_dyadic_interval (A : ℕ) (hA : 3 ≤ A) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * A - 1 := by
  obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_dyadic_interval A (by omega)
  by_cases heq : 2 ^ k = 2 * A
  · have hpos : 3 ≤ k := by
      by_contra hlt
      have hk : k = 2 := by omega
      subst hk
      omega
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    exact ⟨k - 1, by omega, by omega, by omega⟩
  · exact ⟨k, hk2, hlo, by omega⟩

/-- Adjacency chain predicate for intermediate vertices `rest` from `a` to `b`. -/
def ChainAdj {V : Type*} (G : SimpleGraph V) (a : V) : List V → V → Prop
  | [], b => G.Adj a b
  | c :: cs, b => G.Adj a c ∧ ChainAdj G c cs b

/-- Construct a `G.Walk a b` from `ChainAdj G a rest b`. -/
def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (rest : List V) (b : V), ChainAdj G a rest b → G.Walk a b
  | _, [], _, h => Walk.cons h Walk.nil
  | _, c :: cs, b, h => Walk.cons h.1 (walkOfChain c cs b h.2)

lemma walkOfChain_length {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b) :
    (walkOfChain a rest b h).length = rest.length + 1 := by
  induction rest generalizing a with
  | nil => rfl
  | cons c cs ih => simp [walkOfChain, ih c h.2]

lemma walkOfChain_support {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b) :
    (walkOfChain a rest b h).support = a :: (rest ++ [b]) := by
  induction rest generalizing a with
  | nil => rfl
  | cons c cs ih => simp [walkOfChain, ih c h.2]

lemma mem_edges_walkOfChain_endpoints {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b) (e : Sym2 V)
    (he : e ∈ (walkOfChain a rest b h).edges) :
    ∀ x ∈ e, x ∈ a :: (rest ++ [b]) := by
  induction rest generalizing a with
  | nil =>
    change e ∈ [s(a, b)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    intro x hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | cons c cs ih =>
    simp only [walkOfChain, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | htail
    · intro x hx
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> simp
    · intro x hx
      exact List.mem_cons_of_mem a (ih c h.2 htail x hx)

lemma walkOfChain_edges_nodup_of_nodup {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b)
    (hnodup : (a :: rest).Nodup)
    (hb : b ∉ rest)
    (hge : a = b → 2 ≤ rest.length) :
    (walkOfChain a rest b h).edges.Nodup := by
  induction rest generalizing a with
  | nil =>
    change ([s(a, b)] : List (Sym2 V)).Nodup
    exact List.nodup_singleton _
  | cons c cs ih =>
    simp only [walkOfChain, Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have ha_not_in_c_cs : a ∉ c :: cs := (List.nodup_cons.mp hnodup).1
      have ha_in_tail : a ∈ c :: (cs ++ [b]) :=
        mem_edges_walkOfChain_endpoints c cs b h.2 s(a, c) hmem a (Sym2.mem_mk_left a c)
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha_in_tail
      have hab : a = b := by
        rcases ha_in_tail with rfl | hcs | rfl
        · exact absurd (List.mem_cons_self ..) ha_not_in_c_cs
        · exact absurd (List.mem_cons_of_mem c hcs) ha_not_in_c_cs
        · rfl
      have hcs_ge1 : 1 ≤ cs.length := by
        have := hge hab
        simp only [List.length_cons] at this
        omega
      have hlast : ∀ (u : V) (ds : List V) (hd : ChainAdj G u ds a),
          a ∉ u :: ds → s(a, c) ∈ (walkOfChain u ds a hd).edges →
          (ds = [] ∧ u = c) ∨ c ∈ ds := by
        intro u ds hd hau hme
        induction ds generalizing u with
        | nil =>
          change s(a, c) ∈ [s(u, a)] at hme
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
          have hc_in : c ∈ s(u, a) := by rw [← hme]; exact Sym2.mem_mk_right a c
          simp only [Sym2.mem_iff] at hc_in
          rcases hc_in with rfl | rfl
          · left; exact ⟨rfl, rfl⟩
          · exact absurd (List.mem_cons_self ..) ha_not_in_c_cs
        | cons d ds' ihd =>
          simp only [walkOfChain, Walk.edges_cons, List.mem_cons] at hme
          rcases hme with hfirst | hrest
          · have ha_in_ud : a ∈ s(u, d) := by rw [← hfirst]; exact Sym2.mem_mk_left a c
            simp only [Sym2.mem_iff] at ha_in_ud
            rcases ha_in_ud with rfl | rfl
            · exact absurd (List.mem_cons_self ..) hau
            · exact absurd (List.mem_cons_of_mem u (List.mem_cons_self ..)) hau
          · have hau' : a ∉ d :: ds' := fun h1 => hau (List.mem_cons_of_mem u h1)
            rcases ihd d hd.2 hau' hrest with ⟨rfl, rfl⟩ | hcin
            · right; exact List.mem_cons_self ..
            · right; exact List.mem_cons_of_mem d hcin
      subst hab
      rcases hlast c cs h.2 ha_not_in_c_cs hmem with ⟨rfl, _⟩ | hc_in_cs
      · simp at hcs_ge1
      · exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 hc_in_cs
    · apply ih c h.2 (List.nodup_cons.mp hnodup).2
      · intro hbc; exact hb (List.mem_cons_of_mem c hbc)
      · intro hcb; exfalso; exact hb (hcb ▸ List.mem_cons_self ..)

/-- Theorem 3: Any `Nodup` cyclic list `a :: rest` (`2 ≤ rest.length`) with `ChainAdj G a rest a`
yields a genuine simple cycle `p : G.Walk a a` of length `rest.length + 1`. -/
theorem walkOfChain_isCycle {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (h : ChainAdj G a rest a)
    (hlen : 2 ≤ rest.length) (hnodup : (a :: rest).Nodup) :
    (walkOfChain a rest a h).IsCycle ∧ (walkOfChain a rest a h).length = rest.length + 1 := by
  have ha_not_in : a ∉ rest := (List.nodup_cons.mp hnodup).1
  have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
  have hedges : (walkOfChain a rest a h).edges.Nodup :=
    walkOfChain_edges_nodup_of_nodup a rest a h hnodup ha_not_in (fun _ => hlen)
  have hne : walkOfChain a rest a h ≠ Walk.nil := by
    intro hnil
    have h0 := congrArg Walk.length hnil
    rw [walkOfChain_length] at h0
    simp at h0
  have htail : (walkOfChain a rest a h).support.tail.Nodup := by
    rw [walkOfChain_support, List.tail_cons]
    exact List.nodup_append.mpr ⟨hrest_nodup, List.nodup_singleton a, by
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxa; subst hxa; exact ha_not_in hx⟩
  exact ⟨⟨⟨⟨hedges⟩, hne⟩, htail⟩, walkOfChain_length a rest a h⟩

lemma chainAdj_append {V : Type*} {G : SimpleGraph V}
    (a b c : V) (xs ys : List V)
    (h1 : ChainAdj G a xs b) (h2 : ChainAdj G b ys c) :
    ChainAdj G a (xs ++ b :: ys) c := by
  induction xs generalizing a with
  | nil => exact ⟨h1, h2⟩
  | cons x xs' ih => exact ⟨h1.1, ih x h1.2⟩

/-- Theorem 4: Four pairwise distinct vertices forming a 4-cycle yield `HasC4 G` and `HasPow2Cycle G`. -/
theorem hasC4_of_four_verts {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    HasC4 G := by
  have hch : ChainAdj G a [b, c, d] a := ⟨e1, e2, e3, e4⟩
  have hnd : ([a, b, c, d] : List V).Nodup := by
    simp [hab, hac, had, hbc, hbd, hcd]
  obtain ⟨hcyc, hlen⟩ := walkOfChain_isCycle a [b, c, d] hch (by simp) hnd
  exact ⟨a, walkOfChain a [b, c, d] a hch, hcyc, hlen⟩

theorem hasPow2Cycle_of_hasC4 {V : Type*} {G : SimpleGraph V} (h : HasC4 G) :
    HasPow2Cycle G := by
  obtain ⟨v, p, hcyc, hlen⟩ := h
  exact ⟨v, p, hcyc, 2, le_rfl, by omega⟩

/-! ## Part B: Claw-Free `δ(G) ≥ 4` Unconditional Closure -/

/-- Theorem 5: A `P_3` (`a - b - c`) inside `N(v)` forces `HasC4 G`. -/
theorem clawFree_p3_in_neighborhood_has_c4 {V : Type*} {G : SimpleGraph V}
    {v a b c : V} (hva : G.Adj v a) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c)
    (hvb : v ≠ b) (hac : a ≠ c) : HasC4 G := by
  have hva_ne : v ≠ a := G.ne_of_adj hva
  have hvc_ne : v ≠ c := G.ne_of_adj hvc
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  exact hasC4_of_four_verts hva_ne hvb hvc_ne hab_ne hac hbc_ne hva hab hbc hvc.symm

/-- Theorem 6: In any finite claw-free graph, ANY vertex of degree `≥ 5` forces `HasC4 G`. -/
theorem clawFree_deg_ge_five_has_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : IsClawFree G) (v : V) (hdeg : 5 ≤ G.degree v) : HasC4 G := by
  by_contra hno4
  have hcard : 5 ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  have hmem_adj : ∀ u ∈ S, G.Adj v u := fun u hu => (mem_neighborFinset G v u).mp (hS_sub hu)
  have hmax1 : ∀ u ∈ S, ((S.filter (fun w => G.Adj u w)).card ≤ 1) := by
    intro u hu
    by_contra hgt
    have h2 : 2 ≤ (S.filter (fun w => G.Adj u w)).card := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun w => G.Adj u w)).card)
    simp only [Finset.mem_filter] at hw₁ hw₂
    exact hno4 (clawFree_p3_in_neighborhood_has_c4 (hmem_adj w₁ hw₁.1) (hmem_adj w₂ hw₂.1)
      hw₁.2.symm hw₂.2 (G.ne_of_adj (hmem_adj u hu)) hne)
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  set R₁ := (S.erase u₁).filter (fun w => ¬ G.Adj u₁ w)
  have hR₁_card : 3 ≤ R₁.card := by
    have hsplit : ((S.erase u₁).filter (fun w => G.Adj u₁ w)).card + R₁.card = (S.erase u₁).card :=
      Finset.card_filter_add_card_filter_not (fun w => G.Adj u₁ w)
    have herase : (S.erase u₁).card = 4 := by rw [Finset.card_erase_of_mem hu₁, hS_card]
    have hsub_le : ((S.erase u₁).filter (fun w => G.Adj u₁ w)).card ≤ (S.filter (fun w => G.Adj u₁ w)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset u₁ S))
    have h1 := hmax1 u₁ hu₁
    omega
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < R₁.card)
  have hu₂_S : u₂ ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hu₂).1
  have hu₂_ne1 : u₂ ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hu₂).1
  have hu₁₂_nadj : ¬ G.Adj u₁ u₂ := (Finset.mem_filter.mp hu₂).2
  set R₂ := (R₁.erase u₂).filter (fun w => ¬ G.Adj u₂ w)
  have hR₂_card : 1 ≤ R₂.card := by
    have hsplit : ((R₁.erase u₂).filter (fun w => G.Adj u₂ w)).card + R₂.card = (R₁.erase u₂).card :=
      Finset.card_filter_add_card_filter_not (fun w => G.Adj u₂ w)
    have herase : 2 ≤ (R₁.erase u₂).card := by rw [Finset.card_erase_of_mem hu₂]; omega
    have hsub_le : ((R₁.erase u₂).filter (fun w => G.Adj u₂ w)).card ≤ (S.filter (fun w => G.Adj u₂ w)).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx.1)).1, hx.2⟩
    have h2 := hmax1 u₂ hu₂_S
    omega
  obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < R₂.card)
  have hu₃_R₁ : u₃ ∈ R₁ := Finset.mem_of_mem_erase (Finset.mem_filter.mp hu₃).1
  have hu₃_ne2 : u₃ ≠ u₂ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hu₃).1
  have hu₂₃_nadj : ¬ G.Adj u₂ u₃ := (Finset.mem_filter.mp hu₃).2
  have hu₃_S : u₃ ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hu₃_R₁).1
  have hu₃_ne1 : u₃ ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hu₃_R₁).1
  have hu₁₃_nadj : ¬ G.Adj u₁ u₃ := (Finset.mem_filter.mp hu₃_R₁).2
  rcases hcf v u₁ u₂ u₃ (hmem_adj u₁ hu₁) (hmem_adj u₂ hu₂_S) (hmem_adj u₃ hu₃_S)
      hu₂_ne1.symm hu₃_ne2.symm hu₃_ne1.symm with h | h | h
  · exact hu₁₂_nadj h
  · exact hu₂₃_nadj h
  · exact hu₁₃_nadj h

/-- Theorem 7: In a claw-free `C_4`-free graph with `δ(G) ≥ 4`, every vertex has degree `= 4`,
and every neighbor `u` of `v` has a UNIQUE common neighbor with `v` (`N(v) ≅ 2K_2`). -/
theorem clawFree_c4Free_deg_four_unique_mate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : IsClawFree G) (hno4 : ¬ HasC4 G) (hmin : ∀ w : V, 4 ≤ G.degree w) (v : V) :
    G.degree v = 4 ∧ ∀ u : V, G.Adj v u → ∃! w : V, G.Adj v w ∧ G.Adj u w := by
  have hdeg4 : G.degree v = 4 := by
    have hle : G.degree v ≤ 4 := by
      by_contra hgt
      exact hno4 (clawFree_deg_ge_five_has_c4 hcf v (by omega))
    have hge := hmin v
    omega
  refine ⟨hdeg4, fun u hvu => ?_⟩
  have huniq : ∀ w₁ w₂ : V, G.Adj v w₁ → G.Adj u w₁ → G.Adj v w₂ → G.Adj u w₂ → w₁ = w₂ := by
    intro w₁ w₂ hvw₁ huw₁ hvw₂ huw₂
    by_contra hne
    exact hno4 (clawFree_p3_in_neighborhood_has_c4 hvw₁ hvw₂ huw₁.symm huw₂ (G.ne_of_adj hvu) hne)
  set N := G.neighborFinset v
  have hN_card : N.card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg4
  have hu_N : u ∈ N := (mem_neighborFinset G v u).mpr hvu
  set R := N.erase u
  have hR_card : R.card = 3 := by rw [Finset.card_erase_of_mem hu_N, hN_card]
  by_cases hex : ∃ w ∈ R, G.Adj u w
  · obtain ⟨w, hwR, huw⟩ := hex
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_of_mem_erase hwR)
    exact ⟨w, ⟨hvw, huw⟩, fun w' hw' => huniq w' w hw'.1 hw'.2 hvw huw⟩
  · exfalso
    push Not at hex
    obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hR1_card : (R.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxR, hR_card]
    obtain ⟨y, hy1, z, hz1, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < (R.erase x).card)
    have hyR : y ∈ R := Finset.mem_of_mem_erase hy1
    have hzR : z ∈ R := Finset.mem_of_mem_erase hz1
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy1).symm
    have hxz : x ≠ z := (Finset.ne_of_mem_erase hz1).symm
    have hux : u ≠ x := (Finset.ne_of_mem_erase hxR).symm
    have huy : u ≠ y := (Finset.ne_of_mem_erase hyR).symm
    have huz : u ≠ z := (Finset.ne_of_mem_erase hzR).symm
    have hvx : G.Adj v x := (mem_neighborFinset G v x).mp (Finset.mem_of_mem_erase hxR)
    have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (Finset.mem_of_mem_erase hyR)
    have hvz : G.Adj v z := (mem_neighborFinset G v z).mp (Finset.mem_of_mem_erase hzR)
    have hxy_adj : G.Adj x y := by
      rcases hcf v u x y hvu hvx hvy hux hxy huy with h | h | h
      · exact absurd h (hex x hxR)
      · exact h
      · exact absurd h (hex y hyR)
    have hyz_adj : G.Adj y z := by
      rcases hcf v u y z hvu hvy hvz huy hyz huz with h | h | h
      · exact absurd h (hex y hyR)
      · exact h
      · exact absurd h (hex z hzR)
    exact hno4 (clawFree_p3_in_neighborhood_has_c4 hvx hvz hxy_adj hyz_adj (G.ne_of_adj hvy) hxz)

/-- A triangle in `G` represented as a 3-element clique `Finset V`. -/
def Triangle {V : Type*} (G : SimpleGraph V) : Type _ :=
  {T : Finset V // T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y}

/-- Theorem 8: In a `C_4`-free graph, two distinct triangles share at most one vertex. -/
theorem c4Free_triangles_share_at_most_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hno4 : ¬ HasC4 G) (T₁ T₂ : Triangle G) (hne : T₁ ≠ T₂) :
    (T₁.1 ∩ T₂.1).card ≤ 1 := by
  by_contra hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T₁.1 ∩ T₂.1).card)
  simp only [Finset.mem_inter] at ha hb
  have h1_rem : ((T₁.1.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb.1⟩),
        Finset.card_erase_of_mem ha.1, T₁.2.1]
  have h2_rem : ((T₂.1.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb.2⟩),
        Finset.card_erase_of_mem ha.2, T₂.2.1]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1_rem
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h2_rem
  have hc_mem : c ∈ (T₁.1.erase a).erase b := by rw [hc]; simp
  have hd_mem : d ∈ (T₂.1.erase a).erase b := by rw [hd]; simp
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc_mem
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_mem)
  have hc1 : c ∈ T₁.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_mem)
  have hdb : d ≠ b := Finset.ne_of_mem_erase hd_mem
  have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd_mem)
  have hd2 : d ∈ T₂.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem)
  have hcd : c ≠ d := by
    intro heq
    subst heq
    apply hne
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact hxa ▸ ha.2
      · by_cases hxb : x = b
        · exact hxb ▸ hb.2
        · have hx' : x ∈ (T₁.1.erase a).erase b := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          rw [hc, Finset.mem_singleton] at hx'
          exact hx' ▸ hd2
    · intro hx
      by_cases hxa : x = a
      · exact hxa ▸ ha.1
      · by_cases hxb : x = b
        · exact hxb ▸ hb.1
        · have hx' : x ∈ (T₂.1.erase a).erase b := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          rw [hd, Finset.mem_singleton] at hx'
          exact hx' ▸ hc1
  exact hno4 (hasC4_of_four_verts hca.symm hab hda.symm hcb hcd hdb.symm
    (T₁.2.2 a ha.1 c hc1 hca.symm) (T₁.2.2 c hc1 b hb.1 hcb)
    (T₂.2.2 b hb.2 d hd2 hdb.symm) (T₂.2.2 d hd2 a ha.2 hda))

/-- Helper: Build a `Triangle G` from three pairwise adjacent vertices. -/
def mkTriangle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : Triangle G :=
  ⟨{a, b, c}, by
    have h1 : a ≠ b := G.ne_of_adj hab
    have h2 : a ≠ c := G.ne_of_adj hac
    have h3 : b ≠ c := G.ne_of_adj hbc
    simp [Finset.card_insert_of_notMem, h1, h2, h3], by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy⟩

/-- Theorem 9: In a claw-free `C_4`-free graph with `δ(G) ≥ 4`, every vertex `v` lies in
EXACTLY TWO triangles of `G`. -/
theorem clawFree_c4Free_vertex_in_exact_two_triangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : IsClawFree G) (hno4 : ¬ HasC4 G) (hmin : ∀ w : V, 4 ≤ G.degree w) (v : V) :
    ∃ T₁ T₂ : Triangle G, T₁ ≠ T₂ ∧ v ∈ T₁.1 ∧ v ∈ T₂.1 ∧
      ∀ T : Triangle G, v ∈ T.1 → T = T₁ ∨ T = T₂ := by
  obtain ⟨hdeg4, hmate⟩ := clawFree_c4Free_deg_four_unique_mate hcf hno4 hmin v
  set N := G.neighborFinset v
  have hN_card : N.card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg4
  obtain ⟨u₁, hu₁N⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have hvu₁ : G.Adj v u₁ := (mem_neighborFinset G v u₁).mp hu₁N
  obtain ⟨u₂, ⟨hvu₂, hu₁₂⟩, hu₁_uniq⟩ := hmate u₁ hvu₁
  have hu₂N : u₂ ∈ N := (mem_neighborFinset G v u₂).mpr hvu₂
  have hu₁₂_ne : u₁ ≠ u₂ := G.ne_of_adj hu₁₂
  set R := (N.erase u₁).erase u₂
  have hR_card : R.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁₂_ne.symm, hu₂N⟩),
        Finset.card_erase_of_mem hu₁N, hN_card]
  obtain ⟨u₃, hu₃R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hu₃N : u₃ ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃R)
  have hvu₃ : G.Adj v u₃ := (mem_neighborFinset G v u₃).mp hu₃N
  obtain ⟨u₄, ⟨hvu₄, hu₃₄⟩, hu₃_uniq⟩ := hmate u₃ hvu₃
  have hu₃_ne1 : u₃ ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₃R)
  have hu₃_ne2 : u₃ ≠ u₂ := Finset.ne_of_mem_erase hu₃R
  have hu₄_ne1 : u₄ ≠ u₁ := by
    intro h; subst h
    exact hu₃_ne2 (hu₁_uniq u₃ ⟨hvu₃, hu₃₄.symm⟩)
  have hu₄_ne2 : u₄ ≠ u₂ := by
    intro h
    obtain ⟨m₂, _, hm₂_uniq⟩ := hmate u₂ hvu₂
    have heq1 : u₁ = m₂ := hm₂_uniq u₁ ⟨hvu₁, hu₁₂.symm⟩
    have heq3 : u₃ = m₂ := hm₂_uniq u₃ ⟨hvu₃, h ▸ hu₃₄.symm⟩
    exact hu₃_ne1 (heq3.trans heq1.symm)
  let T₁ := mkTriangle v u₁ u₂ hvu₁ hu₁₂ hvu₂
  let T₂ := mkTriangle v u₃ u₄ hvu₃ hu₃₄ hvu₄
  have hTne : T₁ ≠ T₂ := by
    intro heq
    have hmem : u₃ ∈ T₁.1 := by rw [heq]; simp [T₂, mkTriangle]
    simp only [T₁, mkTriangle, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact G.ne_of_adj hvu₃ h.symm
    · exact hu₃_ne1 h
    · exact hu₃_ne2 h
  refine ⟨T₁, T₂, hTne, by simp [T₁, mkTriangle], by simp [T₂, mkTriangle], ?_⟩
  intro T hvT
  have hrem_card : (T.1.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvT, T.2.1]
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.1.erase v).card)
  have hxT : x ∈ T.1 := Finset.mem_of_mem_erase hx
  have hyT : y ∈ T.1 := Finset.mem_of_mem_erase hy
  have hxv : x ≠ v := Finset.ne_of_mem_erase hx
  have hyv : y ≠ v := Finset.ne_of_mem_erase hy
  have hvx : G.Adj v x := T.2.2 v hvT x hxT hxv.symm
  have hvy : G.Adj v y := T.2.2 v hvT y hyT hyv.symm
  have hxy_adj : G.Adj x y := T.2.2 x hxT y hyT hxy
  have hxN : x ∈ N := (mem_neighborFinset G v x).mpr hvx
  have hN_eq : N = {u₁, u₂, u₃, u₄} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2 | h3 | h4
      · rw [h1]; exact hu₁N
      · rw [h2]; exact hu₂N
      · rw [h3]; exact hu₃N
      · rw [h4]; exact (mem_neighborFinset G v u₄).mpr hvu₄
    · have h4 : ({u₁, u₂, u₃, u₄} : Finset V).card = 4 := by
        simp [Finset.card_insert_of_notMem, hu₁₂_ne, hu₃_ne1.symm, hu₄_ne1.symm,
          hu₃_ne2.symm, hu₄_ne2.symm, G.ne_of_adj hu₃₄]
      omega
  have hT_eq_of_pair : ∀ (a b : V) (T' : Triangle G), a ∈ T.1 → b ∈ T.1 → a ≠ b →
      a ∈ T'.1 → b ∈ T'.1 → T = T' := by
    intro a b T' haT hbT hab ha' hb'
    by_contra hne'
    have hle := c4Free_triangles_share_at_most_one hno4 T T' hne'
    have h2 : 2 ≤ (T.1 ∩ T'.1).card := by
      have hsub : ({a, b} : Finset V) ⊆ T.1 ∩ T'.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
      _ ≤ (T.1 ∩ T'.1).card := Finset.card_le_card hsub
    omega
  rw [hN_eq] at hxN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
  rcases hxN with hx1 | hx2 | hx3 | hx4
  · left
    have hy_eq : y = u₂ := hu₁_uniq y ⟨hvy, hx1 ▸ hxy_adj⟩
    exact hT_eq_of_pair x y T₁ hxT hyT hxy (by rw [hx1]; simp [T₁, mkTriangle]) (by rw [hy_eq]; simp [T₁, mkTriangle])
  · left
    obtain ⟨m₂, _, hm₂_uniq⟩ := hmate u₂ hvu₂
    have hy_eq : y = u₁ := (hm₂_uniq y ⟨hvy, hx2 ▸ hxy_adj⟩).trans (hm₂_uniq u₁ ⟨hvu₁, hu₁₂.symm⟩).symm
    exact hT_eq_of_pair x y T₁ hxT hyT hxy (by rw [hx2]; simp [T₁, mkTriangle]) (by rw [hy_eq]; simp [T₁, mkTriangle])
  · right
    have hy_eq : y = u₄ := hu₃_uniq y ⟨hvy, hx3 ▸ hxy_adj⟩
    exact hT_eq_of_pair x y T₂ hxT hyT hxy (by rw [hx3]; simp [T₂, mkTriangle]) (by rw [hy_eq]; simp [T₂, mkTriangle])
  · right
    obtain ⟨m₄, _, hm₄_uniq⟩ := hmate u₄ hvu₄
    have hy_eq : y = u₃ := (hm₄_uniq y ⟨hvy, hx4 ▸ hxy_adj⟩).trans (hm₄_uniq u₃ ⟨hvu₃, hu₃₄.symm⟩).symm
    exact hT_eq_of_pair x y T₂ hxT hyT hxy (by rw [hx4]; simp [T₂, mkTriangle]) (by rw [hy_eq]; simp [T₂, mkTriangle])

/-- The triangle-intersection graph `TriGraph G` on `Triangle G`. -/
def TriGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Triangle G) where
  Adj T₁ T₂ := T₁ ≠ T₂ ∧ ∃ v : V, v ∈ T₁.1 ∧ v ∈ T₂.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨v, h1, h2⟩ := h.2; ⟨v, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Theorem 10: In a claw-free `C_4`-free graph with `δ(G) ≥ 4`, `TriGraph G` is 3-regular. -/
theorem clawFree_c4Free_triGraph_degree_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : IsClawFree G) (hno4 : ¬ HasC4 G) (hmin : ∀ w : V, 4 ≤ G.degree w)
    (T : Triangle G) :
    ∃ T₁ T₂ T₃ : Triangle G, T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃ ∧
      (TriGraph G).Adj T T₁ ∧ (TriGraph G).Adj T T₂ ∧ (TriGraph G).Adj T T₃ := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [T.2.1]; omega : 0 < T.1.card)
  have hrem : (T.1.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, T.2.1]
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.1.erase a).card)
  have hbT : b ∈ T.1 := Finset.mem_of_mem_erase hb
  have hcT : c ∈ T.1 := Finset.mem_of_mem_erase hc
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hother : ∀ x ∈ T.1, ∃ T' : Triangle G, T' ≠ T ∧ x ∈ T'.1 := by
    intro x hx
    obtain ⟨U₁, U₂, hne, hx1, hx2, hall⟩ := clawFree_c4Free_vertex_in_exact_two_triangles hcf hno4 hmin x
    rcases hall T hx with rfl | rfl
    · exact ⟨U₂, hne.symm, hx2⟩
    · exact ⟨U₁, hne, hx1⟩
  obtain ⟨T₁, hT₁ne, ha₁⟩ := hother a ha
  obtain ⟨T₂, hT₂ne, hb₂⟩ := hother b hbT
  obtain ⟨T₃, hT₃ne, hc₃⟩ := hother c hcT
  have hdiff : ∀ (x y : V) (Tx Ty : Triangle G), x ∈ T.1 → y ∈ T.1 → x ≠ y →
      Tx ≠ T → x ∈ Tx.1 → y ∈ Ty.1 → Tx ≠ Ty := by
    intro x y Tx Ty hxT hyT hxy hTxne hxTx hyTy heq
    subst heq
    have hle := c4Free_triangles_share_at_most_one hno4 T Tx hTxne.symm
    have h2 : 2 ≤ (T.1 ∩ Tx.1).card := by
      have hsub : ({x, y} : Finset V) ⊆ T.1 ∩ Tx.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
      _ ≤ (T.1 ∩ Tx.1).card := Finset.card_le_card hsub
    omega
  exact ⟨T₁, T₂, T₃, hdiff a b T₁ T₂ ha hbT hab hT₁ne ha₁ hb₂,
    hdiff a c T₁ T₃ ha hcT hac hT₁ne ha₁ hc₃,
    hdiff b c T₂ T₃ hbT hcT hbc hT₂ne hb₂ hc₃,
    ⟨hT₁ne.symm, a, ha, ha₁⟩, ⟨hT₂ne.symm, b, hbT, hb₂⟩, ⟨hT₃ne.symm, c, hcT, hc₃⟩⟩

/-- Adjacency-list predicate for simple paths in a graph `H`. -/
def IsAdjList {W : Type*} (H : SimpleGraph W) : List W → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => H.Adj a b ∧ IsAdjList H (b :: rest)

lemma isAdjList_getElem {W : Type*} {H : SimpleGraph W} :
    ∀ (l : List W), IsAdjList H l →
      ∀ (i : ℕ) (hi : i + 1 < l.length), H.Adj l[i] l[i + 1]
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: b :: rest, h, 0, _ => h.1
  | _ :: b :: rest, h, i + 1, hi => isAdjList_getElem (b :: rest) h.2 i (by simp at hi ⊢; omega)

/-- Modular arithmetic helper for cyclic indices on `Fin L` (`L ≥ 3`). -/
lemma mod_add_sub_one {L i : ℕ} (hL : 3 ≤ L) (hi : i < L) :
    ((i + L - 1) % L + 1) % L = i := by
  by_cases h0 : i = 0
  · subst h0
    have hlt : L - 1 < L := by omega
    have h1 : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hlt
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : i + L - 1 = (i - 1) + L := by omega
    have hlt : i - 1 < L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

lemma mod_succ_ne_self {L i : ℕ} (hL : 3 ≤ L) (hi : i < L) :
    (i + L - 1) % L ≠ i := by
  by_cases h0 : i = 0
  · subst h0
    have hlt : L - 1 < L := by omega
    rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]; omega
  · have h1 : i + L - 1 = (i - 1) + L := by omega
    have hlt : i - 1 < L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega

/-- Theorem 11: Every finite nonempty simple graph `H` where every vertex has `≥ 2` distinct
neighbors contains a CHORDLESS (induced) simple cycle of length `L ≥ 3`. -/
theorem exists_shortest_induced_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hne : Nonempty W)
    (hdeg2 : ∀ w : W, ∃ u v : W, u ≠ v ∧ H.Adj w u ∧ H.Adj w v) :
    ∃ (L : ℕ) (f : Fin L → W), 3 ≤ L ∧ Function.Injective f ∧
      (∀ i : Fin L, H.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      (∀ i j : Fin L, H.Adj (f i) (f j) →
        (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val) := by
  classical
  let S_lens := (Finset.range (Fintype.card W + 1)).filter
    (fun m => ∃ l : List W, l.length = m ∧ l.Nodup ∧ IsAdjList H l)
  have h1_mem : 1 ∈ S_lens := by
    simp only [S_lens, Finset.mem_filter, Finset.mem_range]
    obtain ⟨w₀⟩ := hne
    exact ⟨Nat.lt_succ_of_le (Fintype.card_pos_iff.mpr ⟨w₀⟩), [w₀], rfl, List.nodup_singleton w₀, trivial⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S_lens id ⟨1, h1_mem⟩
  obtain ⟨l, hllen, hlnd, hladj⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm_ge1 : 1 ≤ m := hm_max 1 h1_mem
  cases l with
  | nil => simp at hllen; omega
  | cons a rest =>
    have hnb_in : ∀ x : W, H.Adj a x → x ∈ rest := by
      intro x hax
      by_contra hxnot
      have hxne : x ≠ a := (H.ne_of_adj hax).symm
      have hx_not_in : x ∉ a :: rest := by simp [hxne, hxnot]
      have hnd' : (x :: a :: rest).Nodup := List.nodup_cons.mpr ⟨hx_not_in, hlnd⟩
      have hadj' : IsAdjList H (x :: a :: rest) := ⟨hax.symm, hladj⟩
      have hle_card : (x :: a :: rest).length ≤ Fintype.card W := by
        simpa using hnd'.length_le_card
      have hmem' : (x :: a :: rest).length ∈ S_lens := by
        simp only [S_lens, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hle_card, x :: a :: rest, rfl, hnd', hadj'⟩
      have hle_m := hm_max (x :: a :: rest).length hmem'
      simp only [id_eq, List.length_cons] at hle_m hllen
      omega
    obtain ⟨u, v, huv, hau, hav⟩ := hdeg2 a
    have hu_in : u ∈ rest := hnb_in u hau
    have hv_in : v ∈ rest := hnb_in v hav
    cases rest with
    | nil => simp at hu_in
    | cons b rest' =>
      have hx_ex : ∃ x ∈ rest', H.Adj a x := by
        by_cases hub : u = b
        · have hvb : v ≠ b := fun h => huv (hub.trans h.symm)
          simp only [List.mem_cons] at hv_in
          exact ⟨v, hv_in.resolve_left hvb, hav⟩
        · simp only [List.mem_cons] at hu_in
          exact ⟨u, hu_in.resolve_left hub, hau⟩
      obtain ⟨x, hx_in, hax⟩ := hx_ex
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hx_in
      have hlen_ab : (a :: b :: rest').length = rest'.length + 2 := by simp
      have cyc_ex : ∃ L : ℕ, 3 ≤ L ∧ ∃ f : Fin L → W, Function.Injective f ∧
          ∀ i : Fin L, H.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
        refine ⟨idx + 3, by omega,
          fun i => (a :: b :: rest')[i.val]'(by have := i.isLt; omega), ?_, ?_⟩
        · intro i j hij
          ext
          exact (List.Nodup.getElem_inj_iff hlnd).mp hij
        · intro i
          by_cases hlast : i.val = idx + 2
          · have hwrap : (i.val + 1) % (idx + 3) = 0 := by
              rw [hlast]; exact Nat.mod_self _
            simp only [hwrap]
            have hcur : (a :: b :: rest')[i.val]'(by have := i.isLt; omega) = x := by
              simp [hlast, hidx_eq]
            rw [hcur]
            exact hax.symm
          · have hlt : i.val + 1 < idx + 3 := by have := i.isLt; omega
            have hmod : (i.val + 1) % (idx + 3) = i.val + 1 := Nat.mod_eq_of_lt hlt
            simp only [hmod]
            exact isAdjList_getElem (a :: b :: rest') hladj i.val (by omega)
      let L := Nat.find cyc_ex
      obtain ⟨hL3, f, hfinj, hfadj⟩ := Nat.find_spec cyc_ex
      refine ⟨L, f, hL3, hfinj, hfadj, ?_⟩
      intro i j hij
      by_contra hnot
      push Not at hnot
      have hne_ij : i ≠ j := fun h => H.loopless.irrefl (f i) (h ▸ hij)
      set d := (j.val + L - i.val) % L with hd_def
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      have hne_v : i.val ≠ j.val := fun h => hne_ij (Fin.ext h)
      have hd_val : (i.val < j.val ∧ d = j.val - i.val) ∨ (j.val < i.val ∧ d = j.val + L - i.val) := by
        by_cases hlt : i.val < j.val
        · left; refine ⟨hlt, ?_⟩
          have h1 : j.val + L - i.val = (j.val - i.val) + L := by omega
          rw [hd_def, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · right; refine ⟨by omega, ?_⟩
          rw [hd_def, Nat.mod_eq_of_lt (by omega)]
      have hd_bounds : 2 ≤ d ∧ d ≤ L - 2 := by
        rcases hd_val with ⟨hlt, hdv⟩ | ⟨hlt, hdv⟩
        · have h1 : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (j.val + 1) % L = if j.val + 1 = L then 0 else j.val + 1 := by
            split_ifs with he
            · rw [he, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [h1, h2] at hnot
          split_ifs at hnot <;> omega
        · have h1 : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (i.val + 1) % L = if i.val + 1 = L then 0 else i.val + 1 := by
            split_ifs with he
            · rw [he, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [h1, h2] at hnot
          split_ifs at hnot <;> omega
      have hlt_L : d + 1 < L := by omega
      have hshort : 3 ≤ d + 1 ∧ ∃ g : Fin (d + 1) → W, Function.Injective g ∧
          ∀ t : Fin (d + 1), H.Adj (g t) (g ⟨(t.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩) := by
        refine ⟨by omega, fun t => f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
        · intro t₁ t₂ ht
          have hf := hfinj ht
          have hv : (i.val + t₁.val) % L = (i.val + t₂.val) % L := congrArg Fin.val hf
          have h1 := t₁.isLt; have h2 := t₂.isLt
          have hmod_eq : ∀ u : ℕ, u < L → (i.val + u) % L = if i.val + u < L then i.val + u else i.val + u - L := by
            intro u hu
            split_ifs with hlt'
            · exact Nat.mod_eq_of_lt hlt'
            · have hsub : i.val + u = (i.val + u - L) + L := by omega
              have hlt2 : i.val + u - L < L := by omega
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hmod_eq t₁.val (by omega), hmod_eq t₂.val (by omega)] at hv
          ext; split_ifs at hv <;> omega
        · intro t
          by_cases hlast : t.val = d
          · have hwrap : (t.val + 1) % (d + 1) = 0 := by rw [hlast]; exact Nat.mod_self _
            simp only [hwrap, Nat.add_zero]
            have heq_j : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
              ext; dsimp; rw [hlast]
              rcases hd_val with ⟨hlt, hdv⟩ | ⟨hlt, hdv⟩
              · rw [hdv]; have : i.val + (j.val - i.val) = j.val := by omega
                rw [this, Nat.mod_eq_of_lt hj_lt]
              · rw [hdv]; have : i.val + (j.val + L - i.val) = j.val + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
            have heq_i : (⟨i.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
              ext; dsimp; exact Nat.mod_eq_of_lt hi_lt
            rw [heq_j, heq_i]
            exact hij.symm
          · have hmod : (t.val + 1) % (d + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            have hstep := hfadj ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨(((i.val + t.val) % L) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp; rw [Nat.mod_add_mod, add_assoc]
            rwa [heq] at hstep
      exact Nat.find_min cyc_ex hlt_L hshort

/-- Theorem 12 (Dyadic Triangle-Ring Realization): Given a chordless cycle `T_0, ..., T_{L-1}`
(`L ≥ 3`) in `TriGraph G` under `IsClawFree G`, `¬HasC4 G`, `δ(G) ≥ 4`, for EVERY `t ≤ L`,
`G` contains a genuine simple cycle (`p.IsCycle`) of length `L + t`. -/
theorem triangle_ring_realizes_dyadic_interval {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : IsClawFree G) (hno4 : ¬ HasC4 G) (hmin : ∀ w : V, 4 ≤ G.degree w)
    {L : ℕ} (hL3 : 3 ≤ L) (T : Fin L → Triangle G) (hTinj : Function.Injective T)
    (hTadj : ∀ i : Fin L, (TriGraph G).Adj (T i) (T ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hTchord : ∀ i j : Fin L, (TriGraph G).Adj (T i) (T j) →
      (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val)
    (t : ℕ) (ht : t ≤ L) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L + t := by
  classical
  let nextIdx (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let prevIdx (i : Fin L) : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ i : Fin L, nextIdx (prevIdx i) = i := by
    intro i; ext; exact mod_add_sub_one hL3 i.isLt
  have hprev_next : ∀ i : Fin L, prevIdx (nextIdx i) = i := by
    intro i; ext; dsimp [prevIdx, nextIdx]
    have hi := i.isLt
    by_cases hlast : i.val + 1 = L
    · have hlt : L - 1 < L := by omega
      rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hlt]; omega
    · have hlt : i.val + 1 < L := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : i.val + 1 + L - 1 = i.val + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hprev_ne : ∀ i : Fin L, prevIdx i ≠ i := by
    intro i h; exact mod_succ_ne_self hL3 i.isLt (congrArg Fin.val h)
  have hnext_ne_prev : ∀ i : Fin L, nextIdx i ≠ prevIdx i := by
    intro i h
    have hv := congrArg Fin.val h; dsimp [nextIdx, prevIdx] at hv
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · have hlt1 : 1 < L := by omega
      have hlt2 : L - 1 < L := by omega
      rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
    · by_cases hlast : i.val + 1 = L
      · rw [hlast, Nat.mod_self] at hv
        have h1 : i.val + L - 1 = (i.val - 1) + L := by omega
        have hlt2 : i.val - 1 < L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv; omega
      · have hlt1 : i.val + 1 < L := by omega
        have hlt2 : i.val - 1 < L := by omega
        rw [Nat.mod_eq_of_lt hlt1] at hv
        have h1 : i.val + L - 1 = (i.val - 1) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv; omega
  let a : Fin L → V := fun i => (hTadj i).2.choose
  have ha_mem1 : ∀ i : Fin L, a i ∈ (T i).1 := fun i => (hTadj i).2.choose_spec.1
  have ha_mem2 : ∀ i : Fin L, a i ∈ (T (nextIdx i)).1 := fun i => (hTadj i).2.choose_spec.2
  have ha_prev_mem : ∀ i : Fin L, a (prevIdx i) ∈ (T i).1 := by
    intro i; have h := ha_mem2 (prevIdx i); rwa [hnext_prev i] at h
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨U₁, U₂, _, _, _, hall⟩ := clawFree_c4Free_vertex_in_exact_two_triangles hcf hno4 hmin (a i)
    have hTi : T i = U₁ ∨ T i = U₂ := hall (T i) (ha_mem1 i)
    have hTn : T (nextIdx i) = U₁ ∨ T (nextIdx i) = U₂ := hall (T (nextIdx i)) (ha_mem2 i)
    have hTj : T j = U₁ ∨ T j = U₂ := hall (T j) (hij ▸ ha_mem1 j)
    have hTjn : T (nextIdx j) = U₁ ∨ T (nextIdx j) = U₂ := hall (T (nextIdx j)) (hij ▸ ha_mem2 j)
    have hne_i : T i ≠ T (nextIdx i) := (hTadj i).1
    have hne_j : T j ≠ T (nextIdx j) := (hTadj j).1
    have hcase : j = nextIdx i ∧ nextIdx j = i := by
      rcases hTi with h1 | h1 <;> rcases hTn with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_i
      · rcases hTj with h3 | h3
        · exact absurd (hTinj (h1.trans h3.symm)) hne
        · rcases hTjn with h4 | h4
          · exact ⟨hTinj (h3.trans h2.symm), hTinj (h4.trans h1.symm)⟩
          · exact absurd (h3.trans h4.symm) hne_j
      · rcases hTj with h3 | h3
        · rcases hTjn with h4 | h4
          · exact absurd (h3.trans h4.symm) hne_j
          · exact ⟨hTinj (h3.trans h2.symm), hTinj (h4.trans h1.symm)⟩
        · exact absurd (hTinj (h1.trans h3.symm)) hne
      · exact absurd (h1.trans h2.symm) hne_i
    have h1 : nextIdx i = prevIdx i := by
      rw [← hcase.1, ← hprev_next j, hcase.2]
    exact hnext_ne_prev i h1
  have hc_ex : ∀ i : Fin L, ∃ c ∈ (T i).1, c ≠ a (prevIdx i) ∧ c ≠ a i := by
    intro i
    have h1 : a (prevIdx i) ∈ (T i).1 := ha_prev_mem i
    have h2 : a i ∈ (T i).1 := ha_mem1 i
    have hne : a (prevIdx i) ≠ a i := fun h => hprev_ne i (ha_inj h)
    have hcard : (((T i).1.erase (a (prevIdx i))).erase (a i)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, h2⟩),
          Finset.card_erase_of_mem h1, (T i).2.1]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (((T i).1.erase (a (prevIdx i))).erase (a i)).card)
    exact ⟨c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc), Finset.ne_of_mem_erase hc⟩
  let c : Fin L → V := fun i => (hc_ex i).choose
  have hc_mem : ∀ i : Fin L, c i ∈ (T i).1 := fun i => (hc_ex i).choose_spec.1
  have hc_ne_prev : ∀ i : Fin L, c i ≠ a (prevIdx i) := fun i => (hc_ex i).choose_spec.2.1
  have hc_ne_cur : ∀ i : Fin L, c i ≠ a i := fun i => (hc_ex i).choose_spec.2.2
  have hc_ne_a : ∀ i j : Fin L, c i ≠ a j := by
    intro i j hij
    by_cases h1 : j = i
    · exact hc_ne_cur i (h1 ▸ hij)
    · by_cases h2 : j = prevIdx i
      · exact hc_ne_prev i (h2 ▸ hij)
      · obtain ⟨U₁, U₂, _, _, _, hall⟩ := clawFree_c4Free_vertex_in_exact_two_triangles hcf hno4 hmin (a j)
        have hTi : T i = U₁ ∨ T i = U₂ := hall (T i) (hij ▸ hc_mem i)
        have hTj : T j = U₁ ∨ T j = U₂ := hall (T j) (ha_mem1 j)
        have hTjn : T (nextIdx j) = U₁ ∨ T (nextIdx j) = U₂ := hall (T (nextIdx j)) (ha_mem2 j)
        have hne_j : T j ≠ T (nextIdx j) := (hTadj j).1
        have heq : T i = T j ∨ T i = T (nextIdx j) := by
          rcases hTj with h3 | h3 <;> rcases hTjn with h4 | h4
          · exact absurd (h3.trans h4.symm) hne_j
          · rcases hTi with h5 | h5
            · left; exact h5.trans h3.symm
            · right; exact h5.trans h4.symm
          · rcases hTi with h5 | h5
            · right; exact h5.trans h4.symm
            · left; exact h5.trans h3.symm
          · exact absurd (h3.trans h4.symm) hne_j
        rcases heq with h5 | h5
        · exact h1 (hTinj h5).symm
        · have hj_prev : j = prevIdx i := by
            rw [← hprev_next j, ← hTinj h5]
          exact h2 hj_prev
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hadj_ij : (TriGraph G).Adj (T i) (T j) := ⟨fun h => hne (hTinj h), c i, hc_mem i, hij ▸ hc_mem j⟩
    rcases hTchord i j hadj_ij with hcon | hcon
    · have hj_eq : j = nextIdx i := Fin.ext hcon.symm
      have hle := c4Free_triangles_share_at_most_one hno4 (T i) (T j) (fun h => hne (hTinj h))
      have h2 : 2 ≤ ((T i).1 ∩ (T j).1).card := by
        have hsub : ({a i, c i} : Finset V) ⊆ (T i).1 ∩ (T j).1 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha_mem1 i, hj_eq ▸ ha_mem2 i⟩
          · exact Finset.mem_inter.mpr ⟨hc_mem i, hij ▸ hc_mem j⟩
        calc 2 = ({a i, c i} : Finset V).card := (Finset.card_pair (hc_ne_cur i).symm).symm
        _ ≤ ((T i).1 ∩ (T j).1).card := Finset.card_le_card hsub
      omega
    · have hi_eq : i = nextIdx j := Fin.ext hcon.symm
      have hle := c4Free_triangles_share_at_most_one hno4 (T i) (T j) (fun h => hne (hTinj h))
      have h2 : 2 ≤ ((T i).1 ∩ (T j).1).card := by
        have hsub : ({a j, c i} : Finset V) ⊆ (T i).1 ∩ (T j).1 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hi_eq ▸ ha_mem2 j, ha_mem1 j⟩
          · exact Finset.mem_inter.mpr ⟨hc_mem i, hij ▸ hc_mem j⟩
        calc 2 = ({a j, c i} : Finset V).card := (Finset.card_pair (hc_ne_a i j).symm).symm
        _ ≤ ((T i).1 ∩ (T j).1).card := Finset.card_le_card hsub
      omega
  have ht_card : t ≤ (Finset.univ : Finset (Fin L)).card := by simpa using ht
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq ht_card
  let seg (i : Fin L) : List V := if i ∈ S then [c i] else []
  have hseg_adj : ∀ i : Fin L, ChainAdj G (a (prevIdx i)) (seg i) (a i) := by
    intro i
    have h1 : a (prevIdx i) ∈ (T i).1 := ha_prev_mem i
    have h2 : a i ∈ (T i).1 := ha_mem1 i
    have hne : a (prevIdx i) ≠ a i := fun h => hprev_ne i (ha_inj h)
    dsimp only [seg]
    split_ifs
    · exact ⟨(T i).2.2 _ h1 _ (hc_mem i) (hc_ne_prev i).symm,
        (T i).2.2 _ (hc_mem i) _ h2 (hc_ne_cur i)⟩
    · exact (T i).2.2 _ h1 _ h2 hne
  have hbuild : ∀ (gap : ℕ) (m : ℕ) (hm : m < L), gap = L - 1 - m →
      ∃ rest : List V,
        ChainAdj G (a (prevIdx ⟨m, hm⟩)) rest (a (prevIdx ⟨0, by omega⟩)) ∧
        rest.length + 1 = ∑ i : Fin L with m ≤ i.val, ((seg i).length + 1) ∧
        (a (prevIdx ⟨m, hm⟩) :: rest).Nodup ∧
        (∀ v ∈ a (prevIdx ⟨m, hm⟩) :: rest,
          (∃ i : Fin L, m ≤ i.val ∧ v = a (prevIdx i)) ∨
          (∃ i : Fin L, m ≤ i.val ∧ v = c i)) := by
    intro gap
    induction gap with
    | zero =>
      intro m hm hgap
      have hmr : m = L - 1 := by omega
      have hlast_eq : a ⟨m, hm⟩ = a (prevIdx ⟨0, by omega⟩) := by
        congr 1; ext; dsimp [prevIdx]
        have hlt : L - 1 < L := by omega
        rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]; exact hmr
      refine ⟨seg ⟨m, hm⟩, hlast_eq ▸ hseg_adj ⟨m, hm⟩, ?_, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter (fun i : Fin L => m ≤ i.val)) = {⟨m, hm⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have := i.isLt; omega
        rw [hfilt, Finset.sum_singleton]
      · dsimp only [seg]
        split_ifs
        · simp [(hc_ne_prev ⟨m, hm⟩).symm]
        · exact List.nodup_singleton _
      · intro v hv
        dsimp only [seg] at hv
        split_ifs at hv
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · left; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
          · right; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          left; exact ⟨⟨m, hm⟩, le_rfl, hv⟩
    | succ g ih =>
      intro m hm hgap
      have hm1 : m + 1 < L := by omega
      obtain ⟨rest', hch', hlen', hnd', hmem'⟩ := ih (m + 1) hm1 (by omega)
      have hmid_eq : a ⟨m, hm⟩ = a (prevIdx ⟨m + 1, hm1⟩) := by
        congr 1; ext; dsimp [prevIdx]
        have h1 : m + 1 + L - 1 = m + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      refine ⟨seg ⟨m, hm⟩ ++ a (prevIdx ⟨m + 1, hm1⟩) :: rest', ?_, ?_, ?_, ?_⟩
      · exact chainAdj_append _ _ _ _ _ (hmid_eq ▸ hseg_adj ⟨m, hm⟩) hch'
      · have hsplit : (Finset.univ.filter (fun i : Fin L => m ≤ i.val)) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin L => m + 1 ≤ i.val)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => m + 1 ≤ i.val) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem]
        simp only [List.length_append, List.length_cons] at hlen' ⊢
        omega
      · have hpart1 : (a (prevIdx ⟨m, hm⟩) :: seg ⟨m, hm⟩).Nodup := by
          dsimp only [seg]; split_ifs
          · simp [(hc_ne_prev ⟨m, hm⟩).symm]
          · exact List.nodup_singleton _
        have hlist : a (prevIdx ⟨m, hm⟩) :: (seg ⟨m, hm⟩ ++ a (prevIdx ⟨m + 1, hm1⟩) :: rest') =
            (a (prevIdx ⟨m, hm⟩) :: seg ⟨m, hm⟩) ++ (a (prevIdx ⟨m + 1, hm1⟩) :: rest') := by simp
        rw [hlist]
        refine List.nodup_append.mpr ⟨hpart1, hnd', fun x hx y hy hxy => ?_⟩
        subst hxy
        have hx_case : x = a (prevIdx ⟨m, hm⟩) ∨ x = c ⟨m, hm⟩ := by
          dsimp only [seg] at hx; split_ifs at hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact Or.inl hx
        rcases hx_case with rfl | rfl
        · rcases hmem' _ hy with ⟨j, hj, heq⟩ | ⟨j, _, heq⟩
          · have hpeq : prevIdx ⟨m, hm⟩ = prevIdx j := ha_inj heq
            have hjeq : (⟨m, hm⟩ : Fin L) = j := by
              rw [← hnext_prev ⟨m, hm⟩, hpeq, hnext_prev j]
            have hv := congrArg Fin.val hjeq; dsimp at hv; omega
          · exact hc_ne_a j (prevIdx ⟨m, hm⟩) heq.symm
        · rcases hmem' _ hy with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
          · exact hc_ne_a ⟨m, hm⟩ (prevIdx j) heq
          · have hjeq := hc_inj heq
            have hv := congrArg Fin.val hjeq; dsimp at hv; omega
      · intro v hv
        have hlist : a (prevIdx ⟨m, hm⟩) :: (seg ⟨m, hm⟩ ++ a (prevIdx ⟨m + 1, hm1⟩) :: rest') =
            (a (prevIdx ⟨m, hm⟩) :: seg ⟨m, hm⟩) ++ (a (prevIdx ⟨m + 1, hm1⟩) :: rest') := by simp
        rw [hlist, List.mem_append] at hv
        rcases hv with h1 | h2
        · dsimp only [seg] at h1; split_ifs at h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · left; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
            · right; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            left; exact ⟨⟨m, hm⟩, le_rfl, h1⟩
        · rcases hmem' v h2 with ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
          · left; exact ⟨j, by omega, heq⟩
          · right; exact ⟨j, by omega, heq⟩
  obtain ⟨rest, hch, hlen, hnd, _⟩ := hbuild (L - 1) 0 (by omega) (by omega)
  have hsum : ∑ i : Fin L with 0 ≤ i.val, ((seg i).length + 1) = L + t := by
    have hfilt : (Finset.univ.filter (fun i : Fin L => 0 ≤ i.val)) = Finset.univ := by ext i; simp
    rw [hfilt, Finset.sum_add_distrib]
    have hseglen : ∀ i : Fin L, (seg i).length = if i ∈ S then 1 else 0 := by
      intro i; dsimp only [seg]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun i _ => hseglen i), Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one, hScard, Finset.sum_const, smul_eq_mul, mul_one]
    simp [add_comm]
  have hlen2 : 2 ≤ rest.length := by rw [hsum] at hlen; omega
  obtain ⟨hcyc, hwalklen⟩ := walkOfChain_isCycle _ rest hch hlen2 hnd
  exact ⟨a (prevIdx ⟨0, by omega⟩), walkOfChain _ rest _ hch, hcyc, by omega⟩

/-- Theorem 13 (MASTER THEOREM 1 — CLAW-FREE `δ(G) ≥ 4` UNCONDITIONAL CLOSURE):
Every finite nonempty simple claw-free (`K_{1,3}`-free) graph with `δ(G) ≥ 4`
unconditionally contains a simple cycle of length `2^k` (`k ≥ 2`). -/
theorem clawFree_delta_ge_four_has_pow2_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : Nonempty V) (hcf : IsClawFree G) (hmin : ∀ v : V, 4 ≤ G.degree v) :
    HasPow2Cycle G := by
  classical
  let : Fintype (Triangle G) := Subtype.fintype _
  by_cases h4 : HasC4 G
  · exact hasPow2Cycle_of_hasC4 h4
  · obtain ⟨v₀⟩ := hne
    obtain ⟨T₀, _, _, _, _, _⟩ := clawFree_c4Free_vertex_in_exact_two_triangles hcf h4 hmin v₀
    have hdeg2 : ∀ T : Triangle G, ∃ U₁ U₂ : Triangle G, U₁ ≠ U₂ ∧
        (TriGraph G).Adj T U₁ ∧ (TriGraph G).Adj T U₂ := by
      intro T
      obtain ⟨T₁, T₂, _, h12, _, _, ha1, ha2, _⟩ := clawFree_c4Free_triGraph_degree_three hcf h4 hmin T
      exact ⟨T₁, T₂, h12, ha1, ha2⟩
    obtain ⟨L, f, hL3, hfinj, hfadj, hfchord⟩ :=
      exists_shortest_induced_cycle (TriGraph G) ⟨T₀⟩ hdeg2
    obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_dyadic_interval L (by omega)
    obtain ⟨v, p, hcyc, hlen⟩ :=
      triangle_ring_realizes_dyadic_interval hcf h4 hmin hL3 f hfinj hfadj hfchord (2 ^ k - L) (by omega)
    exact ⟨v, p, hcyc, k, hk2, by omega⟩

/-- A ring of `L ≥ 3` triangles with `e` non-triangle bridge edges (`e ≤ 1`), where each triangle
`i` has distinct entry/exit ports `pin i ≠ pout i` and third vertex `mid i`, pairwise disjoint across
distinct triangles except when `pout i = pin (i+1)` (no bridge). -/
structure TriangleBridgeRing {V : Type*} (G : SimpleGraph V) (L : ℕ) where
  hL : 3 ≤ L
  pin : Fin L → V
  pout : Fin L → V
  mid : Fin L → V
  isBridge : Fin L → Bool
  hadj_direct : ∀ i, G.Adj (pin i) (pout i)
  hadj_in : ∀ i, G.Adj (pin i) (mid i)
  hadj_out : ∀ i, G.Adj (mid i) (pout i)
  hstep : ∀ i : Fin L,
    if isBridge i then G.Adj (pout i) (pin ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
    else pout i = pin ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  hmid_inj : Function.Injective mid
  hpin_inj : Function.Injective pin
  hmid_ne_pin : ∀ i j, mid i ≠ pin j
  hmid_ne_pout : ∀ i j, mid i ≠ pout j
  hpout_inj : Function.Injective pout
  hbridge_pout_ne_pin : ∀ i j, isBridge i = true → pout i ≠ pin j

/-- Theorem 14 (BRIDGE EXTENSION): Any `TriangleBridgeRing` with at most 1 non-triangle bridge
edge (`e ≤ 1`) realizes every cycle length in `[L + e, 2L + e]`, unconditionally forcing `HasPow2Cycle G`. -/
theorem triangle_bridge_ring_le_one_forces_pow2 {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (R : TriangleBridgeRing G L)
    (he : (Finset.univ.filter (fun i : Fin L => R.isBridge i = true)).card ≤ 1) :
    HasPow2Cycle G := by
  classical
  have hL3 := R.hL
  set E := Finset.univ.filter (fun i : Fin L => R.isBridge i = true)
  set A := L + E.card
  have hA3 : 3 ≤ A := by omega
  obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_strict_dyadic_interval A hA3
  set t := 2 ^ k - A
  have ht_le : t ≤ L := by omega
  have ht_card : t ≤ (Finset.univ : Finset (Fin L)).card := by simpa using ht_le
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq ht_card
  let seg (i : Fin L) : List V :=
    (if i ∈ S then [R.mid i] else []) ++ (if R.isBridge i then [R.pout i] else [])
  have hseg_adj : ∀ i : Fin L,
      ChainAdj G (R.pin i) (seg i) (R.pin ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hs := R.hstep i
    dsimp only [seg]
    cases hb : R.isBridge i with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [← hs]
      split_ifs
      · exact ⟨R.hadj_in i, R.hadj_out i⟩
      · exact R.hadj_direct i
    | true =>
      simp only [hb, ↓reduceIte] at hs
      simp only [↓reduceIte]
      split_ifs
      · exact ⟨R.hadj_in i, R.hadj_out i, hs⟩
      · exact ⟨R.hadj_direct i, hs⟩
  have hseg_mem : ∀ (i : Fin L) (v : V), v ∈ R.pin i :: seg i →
      v = R.pin i ∨ v = R.mid i ∨ (R.isBridge i = true ∧ v = R.pout i) := by
    intro i v hv
    dsimp only [seg] at hv
    cases hb : R.isBridge i with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hv
      split_ifs at hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · left; rfl
        · right; left; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        left; exact hv
    | true =>
      simp only [hb, ↓reduceIte] at hv
      split_ifs at hv
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.nil_append, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · left; rfl
        · right; right; exact ⟨rfl, rfl⟩
  have hseg_nodup : ∀ i : Fin L, (R.pin i :: seg i).Nodup := by
    intro i
    dsimp only [seg]
    cases hb : R.isBridge i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      split_ifs
      · simp [(R.hmid_ne_pin i i).symm]
      · exact List.nodup_singleton _
    | true =>
      simp only [↓reduceIte]
      split_ifs
      · simp [(R.hmid_ne_pin i i).symm, (R.hbridge_pout_ne_pin i i hb).symm, R.hmid_ne_pout i i]
      · simp [(R.hbridge_pout_ne_pin i i hb).symm]
  have hbuild : ∀ (gap : ℕ) (m : ℕ) (hm : m < L), gap = L - 1 - m →
      ∃ rest : List V,
        ChainAdj G (R.pin ⟨m, hm⟩) rest (R.pin ⟨0, by omega⟩) ∧
        rest.length + 1 = ∑ i : Fin L with m ≤ i.val, ((seg i).length + 1) ∧
        (R.pin ⟨m, hm⟩ :: rest).Nodup ∧
        (∀ v ∈ R.pin ⟨m, hm⟩ :: rest,
          (∃ i : Fin L, m ≤ i.val ∧ v = R.pin i) ∨
          (∃ i : Fin L, m ≤ i.val ∧ v = R.mid i) ∨
          (∃ i : Fin L, m ≤ i.val ∧ R.isBridge i = true ∧ v = R.pout i)) := by
    intro gap
    induction gap with
    | zero =>
      intro m hm hgap
      have hmr : m = L - 1 := by omega
      have hwrap : (⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
        ext; dsimp; have : m + 1 = L := by omega
        rw [this, Nat.mod_self]
      refine ⟨seg ⟨m, hm⟩, hwrap ▸ hseg_adj ⟨m, hm⟩, ?_, hseg_nodup ⟨m, hm⟩, ?_⟩
      · have hfilt : (Finset.univ.filter (fun i : Fin L => m ≤ i.val)) = {⟨m, hm⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have := i.isLt; omega
        rw [hfilt, Finset.sum_singleton]
      · intro v hv
        rcases hseg_mem ⟨m, hm⟩ v hv with rfl | rfl | ⟨hb, rfl⟩
        · left; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
        · right; left; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
        · right; right; exact ⟨⟨m, hm⟩, le_rfl, hb, rfl⟩
    | succ g ih =>
      intro m hm hgap
      have hm1 : m + 1 < L := by omega
      obtain ⟨rest', hch', hlen', hnd', hmem'⟩ := ih (m + 1) hm1 (by omega)
      have hnext : (⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨m + 1, hm1⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt hm1
      refine ⟨seg ⟨m, hm⟩ ++ R.pin ⟨m + 1, hm1⟩ :: rest', ?_, ?_, ?_, ?_⟩
      · exact chainAdj_append _ _ _ _ _ (hnext ▸ hseg_adj ⟨m, hm⟩) hch'
      · have hsplit : (Finset.univ.filter (fun i : Fin L => m ≤ i.val)) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin L => m + 1 ≤ i.val)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => m + 1 ≤ i.val) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem]
        simp only [List.length_append, List.length_cons] at hlen' ⊢
        omega
      · have hlist : R.pin ⟨m, hm⟩ :: (seg ⟨m, hm⟩ ++ R.pin ⟨m + 1, hm1⟩ :: rest') =
            (R.pin ⟨m, hm⟩ :: seg ⟨m, hm⟩) ++ (R.pin ⟨m + 1, hm1⟩ :: rest') := by simp
        rw [hlist]
        refine List.nodup_append.mpr ⟨hseg_nodup ⟨m, hm⟩, hnd', fun x hx y hy hxy => ?_⟩
        subst hxy
        rcases hseg_mem ⟨m, hm⟩ x hx with rfl | rfl | ⟨hb, rfl⟩
        · rcases hmem' _ hy with ⟨j, hj, heq⟩ | ⟨j, _, heq⟩ | ⟨j, _, hbj, heq⟩
          · have hv := congrArg Fin.val (R.hpin_inj heq); dsimp at hv; omega
          · exact R.hmid_ne_pin j ⟨m, hm⟩ heq.symm
          · exact R.hbridge_pout_ne_pin j ⟨m, hm⟩ hbj heq.symm
        · rcases hmem' _ hy with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, _, _, heq⟩
          · exact R.hmid_ne_pin ⟨m, hm⟩ j heq
          · have hv := congrArg Fin.val (R.hmid_inj heq); dsimp at hv; omega
          · exact R.hmid_ne_pout ⟨m, hm⟩ j heq
        · rcases hmem' _ hy with ⟨j, _, heq⟩ | ⟨j, _, heq⟩ | ⟨j, hj, _, heq⟩
          · exact R.hbridge_pout_ne_pin ⟨m, hm⟩ j hb heq
          · exact (R.hmid_ne_pout j ⟨m, hm⟩ heq.symm)
          · have hv := congrArg Fin.val (R.hpout_inj heq); dsimp at hv; omega
      · intro v hv
        have hlist : R.pin ⟨m, hm⟩ :: (seg ⟨m, hm⟩ ++ R.pin ⟨m + 1, hm1⟩ :: rest') =
            (R.pin ⟨m, hm⟩ :: seg ⟨m, hm⟩) ++ (R.pin ⟨m + 1, hm1⟩ :: rest') := by simp
        rw [hlist, List.mem_append] at hv
        rcases hv with h1 | h2
        · rcases hseg_mem ⟨m, hm⟩ v h1 with rfl | rfl | ⟨hb, rfl⟩
          · left; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
          · right; left; exact ⟨⟨m, hm⟩, le_rfl, rfl⟩
          · right; right; exact ⟨⟨m, hm⟩, le_rfl, hb, rfl⟩
        · rcases hmem' v h2 with ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ | ⟨j, hj, hbj, heq⟩
          · left; exact ⟨j, by omega, heq⟩
          · right; left; exact ⟨j, by omega, heq⟩
          · right; right; exact ⟨j, by omega, hbj, heq⟩
  obtain ⟨rest, hch, hlen, hnd, _⟩ := hbuild (L - 1) 0 (by omega) (by omega)
  have hsum : ∑ i : Fin L with 0 ≤ i.val, ((seg i).length + 1) = 2 ^ k := by
    have hfilt : (Finset.univ.filter (fun i : Fin L => 0 ≤ i.val)) = Finset.univ := by ext i; simp
    rw [hfilt, Finset.sum_add_distrib]
    have hseglen : ∀ i : Fin L, (seg i).length = (if i ∈ S then 1 else 0) + (if i ∈ E then 1 else 0) := by
      intro i; dsimp only [seg, E]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases R.isBridge i <;> split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun i _ => hseglen i), Finset.sum_add_distrib,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one, hScard,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_const, smul_eq_mul, mul_one]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hlen2 : 2 ≤ rest.length := by
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  obtain ⟨hcyc, hwalklen⟩ := walkOfChain_isCycle _ rest hch hlen2 hnd
  exact ⟨R.pin ⟨0, by omega⟩, walkOfChain _ rest _ hch, hcyc, k, hk2, by omega⟩

/-! ## Part C: Universal Line Graph `L(H)` Closure for ALL `δ(H) ≥ 3` Graphs -/

/-- Theorem 15: Every line graph `LineGraph H` is claw-free (`K_{1,3}`-free). -/
theorem lineGraph_isClawFree {V : Type*} (H : SimpleGraph V) :
    IsClawFree (LineGraph H) := by
  intro e e₁ e₂ e₃ h1 h2 h3 h12 h23 h13
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    obtain ⟨x₁, hx₁e, hx₁1⟩ := h1.2
    obtain ⟨x₂, hx₂e, hx₂2⟩ := h2.2
    obtain ⟨x₃, hx₃e, hx₃3⟩ := h3.2
    simp only [Sym2.mem_iff] at hx₁e hx₂e hx₃e
    rcases hx₁e with h1u | h1v <;> rcases hx₂e with h2u | h2v <;> rcases hx₃e with h3u | h3v
    · exact Or.inl ⟨h12, u, h1u ▸ hx₁1, h2u ▸ hx₂2⟩
    · exact Or.inl ⟨h12, u, h1u ▸ hx₁1, h2u ▸ hx₂2⟩
    · exact Or.inr (Or.inr ⟨h13, u, h1u ▸ hx₁1, h3u ▸ hx₃3⟩)
    · exact Or.inr (Or.inl ⟨h23, v, h2v ▸ hx₂2, h3v ▸ hx₃3⟩)
    · exact Or.inr (Or.inl ⟨h23, u, h2u ▸ hx₂2, h3u ▸ hx₃3⟩)
    · exact Or.inr (Or.inr ⟨h13, v, h1v ▸ hx₁1, h3v ▸ hx₃3⟩)
    · exact Or.inl ⟨h12, v, h1v ▸ hx₁1, h2v ▸ hx₂2⟩
    · exact Or.inl ⟨h12, v, h1v ▸ hx₁1, h2v ▸ hx₂2⟩

/-- Theorem 16: If `δ(H) ≥ 3`, then every vertex of `LineGraph H` has degree `≥ 4`. -/
theorem lineGraph_degree_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel (LineGraph H).Adj]
    (hmin : ∀ v : V, 3 ≤ H.degree v) (e : H.edgeSet) :
    4 ≤ (LineGraph H).degree e := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := hs
    have huv_ne : u ≠ v := H.ne_of_adj huv
    have hu_rem : 2 ≤ ((H.neighborFinset u).erase v).card := by
      have hv_in : v ∈ H.neighborFinset u := (mem_neighborFinset H u v).mpr huv
      rw [Finset.card_erase_of_mem hv_in, SimpleGraph.card_neighborFinset_eq_degree]
      have := hmin u; omega
    have hv_rem : 2 ≤ ((H.neighborFinset v).erase u).card := by
      have hu_in : u ∈ H.neighborFinset v := (mem_neighborFinset H v u).mpr huv.symm
      rw [Finset.card_erase_of_mem hu_in, SimpleGraph.card_neighborFinset_eq_degree]
      have := hmin v; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < ((H.neighborFinset u).erase v).card)
    obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < ((H.neighborFinset v).erase u).card)
    have hu₁_adj : H.Adj u u₁ := (mem_neighborFinset H u u₁).mp (Finset.mem_of_mem_erase hu₁)
    have hu₂_adj : H.Adj u u₂ := (mem_neighborFinset H u u₂).mp (Finset.mem_of_mem_erase hu₂)
    have hv₁_adj : H.Adj v v₁ := (mem_neighborFinset H v v₁).mp (Finset.mem_of_mem_erase hv₁)
    have hv₂_adj : H.Adj v v₂ := (mem_neighborFinset H v v₂).mp (Finset.mem_of_mem_erase hv₂)
    have hu₁_nev : u₁ ≠ v := Finset.ne_of_mem_erase hu₁
    have hu₂_nev : u₂ ≠ v := Finset.ne_of_mem_erase hu₂
    have hv₁_neu : v₁ ≠ u := Finset.ne_of_mem_erase hv₁
    have hv₂_neu : v₂ ≠ u := Finset.ne_of_mem_erase hv₂
    let e0 : H.edgeSet := ⟨s(u, v), hs⟩
    let eu1 : H.edgeSet := ⟨s(u, u₁), hu₁_adj⟩
    let eu2 : H.edgeSet := ⟨s(u, u₂), hu₂_adj⟩
    let ev1 : H.edgeSet := ⟨s(v, v₁), hv₁_adj⟩
    let ev2 : H.edgeSet := ⟨s(v, v₂), hv₂_adj⟩
    have hpair_ne : ∀ (a b c d : V), (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → s(a, b) ≠ s(c, d) := by
      intro a b c d h heq
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : a ∈ s(c, d) := heq ▸ Sym2.mem_mk_left a b
        simp only [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> contradiction
      · have : b ∈ s(c, d) := heq ▸ Sym2.mem_mk_right a b
        simp only [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> contradiction
    have hne_u1_0 : eu1 ≠ e0 := fun h => hpair_ne u u₁ u v (Or.inr ⟨(H.ne_of_adj hu₁_adj).symm, hu₁_nev⟩) (congrArg Subtype.val h)
    have hne_u2_0 : eu2 ≠ e0 := fun h => hpair_ne u u₂ u v (Or.inr ⟨(H.ne_of_adj hu₂_adj).symm, hu₂_nev⟩) (congrArg Subtype.val h)
    have hne_v1_0 : ev1 ≠ e0 := fun h => hpair_ne v v₁ u v (Or.inr ⟨hv₁_neu, (H.ne_of_adj hv₁_adj).symm⟩) (congrArg Subtype.val h)
    have hne_v2_0 : ev2 ≠ e0 := fun h => hpair_ne v v₂ u v (Or.inr ⟨hv₂_neu, (H.ne_of_adj hv₂_adj).symm⟩) (congrArg Subtype.val h)
    have hne_u1_u2 : eu1 ≠ eu2 := fun h => hpair_ne u u₁ u u₂ (Or.inr ⟨(H.ne_of_adj hu₁_adj).symm, hu₁₂⟩) (congrArg Subtype.val h)
    have hne_v1_v2 : ev1 ≠ ev2 := fun h => hpair_ne v v₁ v v₂ (Or.inr ⟨(H.ne_of_adj hv₁_adj).symm, hv₁₂⟩) (congrArg Subtype.val h)
    have hne_u1_v1 : eu1 ≠ ev1 := fun h => hpair_ne u u₁ v v₁ (Or.inl ⟨huv_ne, hv₁_neu.symm⟩) (congrArg Subtype.val h)
    have hne_u1_v2 : eu1 ≠ ev2 := fun h => hpair_ne u u₁ v v₂ (Or.inl ⟨huv_ne, hv₂_neu.symm⟩) (congrArg Subtype.val h)
    have hne_u2_v1 : eu2 ≠ ev1 := fun h => hpair_ne u u₂ v v₁ (Or.inl ⟨huv_ne, hv₁_neu.symm⟩) (congrArg Subtype.val h)
    have hne_u2_v2 : eu2 ≠ ev2 := fun h => hpair_ne u u₂ v v₂ (Or.inl ⟨huv_ne, hv₂_neu.symm⟩) (congrArg Subtype.val h)
    have hsub : ({eu1, eu2, ev1, ev2} : Finset H.edgeSet) ⊆ (LineGraph H).neighborFinset e0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hne_u1_0.symm, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u u₁⟩
      · exact ⟨hne_u2_0.symm, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u u₂⟩
      · exact ⟨hne_v1_0.symm, v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v v₁⟩
      · exact ⟨hne_v2_0.symm, v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v v₂⟩
    have hcard4 : ({eu1, eu2, ev1, ev2} : Finset H.edgeSet).card = 4 := by
      simp [Finset.card_insert_of_notMem, hne_u1_u2, hne_u1_v1, hne_u1_v2, hne_u2_v1, hne_u2_v2, hne_v1_v2]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc 4 = ({eu1, eu2, ev1, ev2} : Finset H.edgeSet).card := hcard4.symm
    _ ≤ ((LineGraph H).neighborFinset e0).card := Finset.card_le_card hsub

/-- Theorem 17 (MASTER THEOREM 2 — UNIVERSAL LINE GRAPH CLOSURE):
For EVERY finite nonempty simple graph `H` with `δ(H) ≥ 3`, its line graph `LineGraph H`
unconditionally contains a simple cycle of length `2^k` (`k ≥ 2`). -/
theorem lineGraph_delta_ge_three_has_pow2_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hne : Nonempty V) (hmin : ∀ v : V, 3 ≤ H.degree v) :
    HasPow2Cycle (LineGraph H) := by
  classical
  let : Fintype H.edgeSet := Subtype.fintype _
  obtain ⟨v₀⟩ := hne
  have hpos : 0 < (H.neighborFinset v₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hmin v₀; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
  have hene : Nonempty H.edgeSet := ⟨⟨s(v₀, u₀), (mem_neighborFinset H v₀ u₀).mp hu₀⟩⟩
  exact clawFree_delta_ge_four_has_pow2_cycle hene (lineGraph_isClawFree H) (lineGraph_degree_ge_four hmin)

/-! ## Part D: Simplicial / Chordal & `P_4`-Free (Cograph) `δ(G) ≥ 3` Unconditional Closures -/

/-- Theorem 18: Any finite simple graph containing a simplicial vertex `v` of degree `≥ 3`
(in particular, every finite chordal graph with `δ(G) ≥ 3`) unconditionally contains `C_4`. -/
theorem simplicial_deg_ge_three_has_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (hsimp : IsSimplicial G v) (hdeg : 3 ≤ G.degree v) :
    HasC4 G := by
  have hcard : 3 ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hrem : 2 ≤ ((G.neighborFinset v).erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset v).erase a).card)
  have hva : G.Adj v a := (mem_neighborFinset G v a).mp ha
  have hvb : G.Adj v b := (mem_neighborFinset G v b).mp (Finset.mem_of_mem_erase hb)
  have hvc : G.Adj v c := (mem_neighborFinset G v c).mp (Finset.mem_of_mem_erase hc)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase hc).symm
  exact hasC4_of_four_verts (G.ne_of_adj hva) (G.ne_of_adj hvb) (G.ne_of_adj hvc) hab hac hbc
    hva (hsimp a b hva hvb hab) (hsimp b c hvb hvc hbc) hvc.symm

theorem simplicial_deg_ge_three_has_pow2_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (hsimp : IsSimplicial G v) (hdeg : 3 ≤ G.degree v) :
    HasPow2Cycle G :=
  hasPow2Cycle_of_hasC4 (simplicial_deg_ge_three_has_c4 v hsimp hdeg)

/-- Induced-subgraph reachability inside a finite vertex set `S : Finset V`. -/
def ReachIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ (l : List V), u ∈ S ∧ v ∈ S ∧ (∀ x ∈ l, x ∈ S) ∧
    (l = [] ∧ u = v ∨ ∃ (mid : List V), l = mid ++ [v] ∧ ChainAdj G u mid v)

lemma reachIn_refl {V : Type*} (G : SimpleGraph V) (S : Finset V) {u : V} (hu : u ∈ S) :
    ReachIn G S u u := ⟨[], hu, hu, by simp, Or.inl ⟨rfl, rfl⟩⟩

lemma reachIn_edge {V : Type*} (G : SimpleGraph V) (S : Finset V) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) : ReachIn G S u v :=
  ⟨[v], hu, hv, by simp [hv], Or.inr ⟨[], rfl, h⟩⟩

lemma reachIn_trans {V : Type*} (G : SimpleGraph V) (S : Finset V) {u v w : V}
    (h1 : ReachIn G S u v) (h2 : ReachIn G S v w) : ReachIn G S u w := by
  obtain ⟨l₁, hu, hv, hmem1, hc1⟩ := h1
  obtain ⟨l₂, _, hw, hmem2, hc2⟩ := h2
  rcases hc1 with ⟨_, rfl⟩ | ⟨m₁, rfl, hch1⟩
  · exact ⟨l₂, hu, hw, hmem2, hc2⟩
  · rcases hc2 with ⟨_, rfl⟩ | ⟨m₂, rfl, hch2⟩
    · exact ⟨m₁ ++ [v], hu, hw, hmem1, Or.inr ⟨m₁, rfl, hch1⟩⟩
    · refine ⟨(m₁ ++ v :: m₂) ++ [w], hu, hw, ?_, Or.inr ⟨m₁ ++ v :: m₂, rfl, chainAdj_append u v w m₁ m₂ hch1 hch2⟩⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (h | rfl | h) | rfl
      · exact hmem1 x (List.mem_append_left [v] h)
      · exact hv
      · exact hmem2 x (List.mem_append_left [w] h)
      · exact hw

lemma chainAdj_rev {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (mid : List V) (b : V), ChainAdj G a mid b → ChainAdj G b mid.reverse a
  | _, [], _, h => h.symm
  | a, c :: cs, b, h => by
    have hr := chainAdj_rev c cs b h.2
    simp only [List.reverse_cons]
    exact chainAdj_append b c a cs.reverse [] hr h.1.symm

lemma reachIn_symm {V : Type*} (G : SimpleGraph V) (S : Finset V) {u v : V}
    (h : ReachIn G S u v) : ReachIn G S v u := by
  obtain ⟨_, hu, hv, hmem, hc⟩ := h
  rcases hc with ⟨_, rfl⟩ | ⟨mid, rfl, hch⟩
  · exact reachIn_refl G S hu
  · refine ⟨mid.reverse ++ [u], hv, hu, ?_, Or.inr ⟨mid.reverse, rfl, chainAdj_rev u mid v hch⟩⟩
    intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | rfl
    · exact hmem x (List.mem_append_left [v] h)
    · exact hu

/-- `S` is connected in `G`. -/
def IsConnIn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v

/-- Removing a vertex of maximum shortest-path distance from a root preserves connectedness. -/
lemma exists_noncut_vertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hcard : 2 ≤ S.card) (hconn : IsConnIn G S) :
    ∃ v ∈ S, IsConnIn G (S.erase v) := by
  classical
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hex : ∀ u ∈ S, ∃ k : ℕ, ∃ l : List V, l.length = k ∧ (∀ x ∈ l, x ∈ S) ∧
      (l = [] ∧ r = u ∨ ∃ mid : List V, l = mid ++ [u] ∧ ChainAdj G r mid u) := by
    intro u hu
    obtain ⟨l, _, _, hm, hc⟩ := hconn r hr u hu
    exact ⟨l.length, l, rfl, hm, hc⟩
  let dist (u : V) : ℕ :=
    if hu : u ∈ S then Nat.find (hex u hu) else 0
  obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S dist ⟨r, hr⟩
  have hvr : v ≠ r := by
    intro heq; subst heq
    obtain ⟨u, huS, hur⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
    have hdv0 : dist v = 0 := by
      simp only [dist, hr, ↓reduceDIte]
      have hle0 : Nat.find (hex v hr) ≤ ([] : List V).length :=
        Nat.find_min' (hex v hr) ⟨[], rfl, by simp, Or.inl ⟨rfl, rfl⟩⟩
      simp only [List.length_nil, Nat.le_zero] at hle0
      exact hle0
    have hdu_pos : 0 < dist u := by
      simp only [dist, huS, ↓reduceDIte]
      by_contra h0
      have h0' : Nat.find (hex u huS) = 0 := by omega
      obtain ⟨l, hlen, _, hc⟩ := Nat.find_spec (hex u huS)
      rw [h0'] at hlen
      rcases hc with ⟨_, rfl⟩ | ⟨mid, rfl, _⟩
      · exact hur rfl
      · simp at hlen
    have hle := hvmax u huS
    omega
  refine ⟨v, hvS, ?_⟩
  have hreach_r : ∀ u ∈ S.erase v, ReachIn G (S.erase v) r u := by
    intro u hu
    have huS : u ∈ S := Finset.mem_of_mem_erase hu
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    have hr' : r ∈ S.erase v := Finset.mem_erase.mpr ⟨hvr.symm, hr⟩
    obtain ⟨l, hlen, hlmem, hlc⟩ := Nat.find_spec (hex u huS)
    have hv_notin : v ∉ l := by
      intro hv_in
      rcases hlc with ⟨rfl, _⟩ | ⟨mid, rfl, hch⟩
      · simp at hv_in
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv_in
        rcases hv_in with hv_mid | rfl
        · have hprefix : ∀ (a : V) (ms : List V) (b : V), ChainAdj G a ms b →
              (∀ x ∈ ms, x ∈ S) → v ∈ ms →
              ∃ p : List V, p.length < ms.length ∧ (∀ x ∈ p, x ∈ S) ∧ ChainAdj G a p v := by
            intro a ms b hch' hms hvin
            induction ms generalizing a with
            | nil => simp at hvin
            | cons c cs ih =>
              simp only [List.mem_cons] at hvin
              rcases hvin with rfl | hcs
              · exact ⟨[], by simp, by simp, hch'.1⟩
              · obtain ⟨p, hplen, hpmem, hpch⟩ := ih c hch'.2 (fun x hx => hms x (List.mem_cons_of_mem c hx)) hcs
                refine ⟨c :: p, by simp; omega, ?_, ⟨hch'.1, hpch⟩⟩
                intro x hx; simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hms x (List.mem_cons_self ..)
                · exact hpmem x hx'
          obtain ⟨p, hplen, hpmem, hpch⟩ :=
            hprefix r mid u hch (fun x hx => hlmem x (List.mem_append_left [u] hx)) hv_mid
          have hdv_le : dist v ≤ (p ++ [v]).length := by
            simp only [dist, hvS, ↓reduceDIte]
            refine Nat.find_min' (hex v hvS) ⟨p ++ [v], rfl, ?_, Or.inr ⟨p, rfl, hpch⟩⟩
            intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx' | rfl
            · exact hpmem x hx'
            · exact hvS
          have hdu_eq : dist u = mid.length + 1 := by
            simp only [dist, huS, ↓reduceDIte]
            simp only [List.length_append, List.length_singleton] at hlen
            omega
          have hle := hvmax u huS
          simp only [List.length_append, List.length_singleton] at hdv_le
          omega
        · exact huv rfl
    refine ⟨l, hr', hu, fun x hx => Finset.mem_erase.mpr ⟨fun h => hv_notin (h ▸ hx), hlmem x hx⟩, hlc⟩
  intro x hx y hy
  exact reachIn_trans G (S.erase v) (reachIn_symm G (S.erase v) (hreach_r x hx)) (hreach_r y hy)

/-- Theorem 19 (Seinsche's Join-Partition Theorem, 1974): Every finite connected `P_4`-free graph
on `≥ 2` vertices partitions into two nonempty disjoint sets `A, B` with complete join. -/
theorem p4Free_exists_join_partition {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hp4 : IsP4Free G) (S : Finset V) (hcard : 2 ≤ S.card) (hconn : IsConnIn G S) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨v, hvS, hconn'⟩ := exists_noncut_vertex G S (by omega) hconn
    set S' := S.erase v
    have hS'_card : S'.card = n - 1 := by rw [Finset.card_erase_of_mem hvS, hn]
    by_cases h2 : n = 2
    · have hS'1 : S'.card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hS'1
      have huS' : u ∈ S' := by rw [hu]; simp
      have huS : u ∈ S := Finset.mem_of_mem_erase huS'
      have huv_ne : u ≠ v := Finset.ne_of_mem_erase huS'
      obtain ⟨_, _, _, hlmem, hlc⟩ := hconn u huS v hvS
      have huv_adj : G.Adj u v := by
        rcases hlc with ⟨_, h⟩ | ⟨mid, rfl, hch⟩
        · exact absurd h huv_ne
        · cases mid with
          | nil => exact hch
          | cons w _ =>
            have hwS : w ∈ S := hlmem w (by simp)
            have hw_ne_u : w ≠ u := (G.ne_of_adj hch.1).symm
            have hS_eq : S = {u, v} := by
              rw [← Finset.insert_erase hvS]
              change insert v S' = {u, v}
              rw [hu]; exact Finset.pair_comm v u
            rw [hS_eq] at hwS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            rcases hwS with rfl | rfl
            · exact absurd rfl hw_ne_u
            · exact hch.1
      refine ⟨{u}, {v}, Finset.singleton_nonempty u, Finset.singleton_nonempty v,
        Finset.disjoint_singleton.mpr huv_ne, ?_, ?_⟩
      · rw [← Finset.insert_erase hvS]
        change {u} ∪ {v} = insert v S'
        rw [hu]; ext x; simp [or_comm]
      · intro a ha b hb
        simp only [Finset.mem_singleton] at ha hb
        subst ha; subst hb; exact huv_adj
    · obtain ⟨A₀, B₀, hA₀, hB₀, hdisj0, hunion0, hjoin0⟩ :=
        ih (n - 1) (by omega) S' (by omega) hconn' hS'_card
      have hnb_ex : ∃ x ∈ S', G.Adj v x := by
        obtain ⟨u, huS'⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
        have huS : u ∈ S := Finset.mem_of_mem_erase huS'
        have huv : u ≠ v := Finset.ne_of_mem_erase huS'
        obtain ⟨_, _, _, hlmem, hlc⟩ := hconn v hvS u huS
        rcases hlc with ⟨_, h⟩ | ⟨mid, rfl, hch⟩
        · exact absurd h.symm huv
        · cases mid with
          | nil => exact ⟨u, huS', hch⟩
          | cons w _ =>
            exact ⟨w, Finset.mem_erase.mpr ⟨(G.ne_of_adj hch.1).symm, hlmem w (by simp)⟩, hch.1⟩
      obtain ⟨x, hxS', hvx⟩ := hnb_ex
      let A := S'.filter (fun y => ReachIn Gᶜ S' x y)
      let B := S' \ A
      have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hxS', reachIn_refl Gᶜ S' hxS'⟩
      have hA_ne : A.Nonempty := ⟨x, hxA⟩
      have hA_sub_S' : A ⊆ S' := Finset.filter_subset _ _
      have hB_ne : B.Nonempty := by
        have hno_cross : ∀ y ∈ A, (x ∈ A₀ → y ∈ A₀) ∧ (x ∈ B₀ → y ∈ B₀) := by
          intro y hy
          have hxy := (Finset.mem_filter.mp hy).2
          obtain ⟨_, _, _, hlmem, hlc⟩ := hxy
          have hstep : ∀ (p : V) (ms : List V) (q : V), ChainAdj Gᶜ p ms q →
              (∀ z ∈ ms, z ∈ S') → p ∈ S' → q ∈ S' →
              (p ∈ A₀ → q ∈ A₀) ∧ (p ∈ B₀ → q ∈ B₀) := by
            intro p ms q hch hms hpS hqS
            induction ms generalizing p with
            | nil =>
              have hpq_nadj : ¬ G.Adj p q := hch.2
              constructor
              · intro hpA₀
                rw [← hunion0, Finset.mem_union] at hqS
                exact hqS.resolve_right (fun hqB₀ => hpq_nadj (hjoin0 p hpA₀ q hqB₀))
              · intro hpB₀
                rw [← hunion0, Finset.mem_union] at hqS
                exact hqS.resolve_left (fun hqA₀ => hpq_nadj (hjoin0 q hqA₀ p hpB₀).symm)
            | cons c cs ih' =>
              have hcS : c ∈ S' := hms c (List.mem_cons_self ..)
              have hpc_nadj : ¬ G.Adj p c := hch.1.2
              have hrec := ih' c hch.2 (fun z hz => hms z (List.mem_cons_of_mem c hz)) hcS
              constructor
              · intro hpA₀
                rw [← hunion0, Finset.mem_union] at hcS
                exact hrec.1 (hcS.resolve_right (fun hcB₀ => hpc_nadj (hjoin0 p hpA₀ c hcB₀)))
              · intro hpB₀
                rw [← hunion0, Finset.mem_union] at hcS
                exact hrec.2 (hcS.resolve_left (fun hcA₀ => hpc_nadj (hjoin0 c hcA₀ p hpB₀).symm))
          rcases hlc with ⟨_, rfl⟩ | ⟨mid, rfl, hch⟩
          · exact ⟨id, id⟩
          · exact hstep x mid y hch (fun z hz => hlmem z (List.mem_append_left [y] hz)) hxS' (hA_sub_S' hy)
        rw [← hunion0, Finset.mem_union] at hxS'
        rcases hxS' with hxA₀ | hxB₀
        · obtain ⟨b, hbB₀⟩ := hB₀
          have hbS' : b ∈ S' := hunion0 ▸ Finset.mem_union_right A₀ hbB₀
          have hbnotA : b ∉ A := fun hbA => Finset.disjoint_left.mp hdisj0 ((hno_cross b hbA).1 hxA₀) hbB₀
          exact ⟨b, Finset.mem_sdiff.mpr ⟨hbS', hbnotA⟩⟩
        · obtain ⟨a, haA₀⟩ := hA₀
          have haS' : a ∈ S' := hunion0 ▸ Finset.mem_union_left B₀ haA₀
          have hanotA : a ∉ A := fun haA => Finset.disjoint_left.mp hdisj0 haA₀ ((hno_cross a haA).2 hxB₀)
          exact ⟨a, Finset.mem_sdiff.mpr ⟨haS', hanotA⟩⟩
      have hjoin_AB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
        intro a ha b hb
        have haS' : a ∈ S' := hA_sub_S' ha
        have hbS' : b ∈ S' := (Finset.mem_sdiff.mp hb).1
        have hbnotA : b ∉ A := (Finset.mem_sdiff.mp hb).2
        have hab_ne : a ≠ b := fun h => hbnotA (h ▸ ha)
        by_contra hnadj
        have hreach : ReachIn Gᶜ S' x b :=
          reachIn_trans Gᶜ S' (Finset.mem_filter.mp ha).2 (reachIn_edge Gᶜ S' haS' hbS' ⟨hab_ne, hnadj⟩)
        exact hbnotA (Finset.mem_filter.mpr ⟨hbS', hreach⟩)
      by_cases hallA : ∀ a ∈ A, G.Adj v a
      · refine ⟨A, insert v B, hA_ne, Finset.insert_nonempty v B, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨fun hvA => Finset.notMem_erase v S (hA_sub_S' hvA), Finset.disjoint_sdiff⟩
        · rw [Finset.union_insert, Finset.union_sdiff_of_subset hA_sub_S', Finset.insert_erase hvS]
        · intro a ha b hb
          simp only [Finset.mem_insert] at hb
          rcases hb with rfl | hbB
          · exact (hallA a ha).symm
          · exact hjoin_AB a ha b hbB
      · by_cases hallB : ∀ b ∈ B, G.Adj v b
        · refine ⟨insert v A, B, Finset.insert_nonempty v A, hB_ne, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨fun hvB => Finset.notMem_erase v S (Finset.mem_sdiff.mp hvB).1, Finset.disjoint_sdiff⟩
          · rw [Finset.insert_union, Finset.union_sdiff_of_subset hA_sub_S', Finset.insert_erase hvS]
          · intro a ha b hb
            simp only [Finset.mem_insert] at ha
            rcases ha with rfl | haA
            · exact hallB b hb
            · exact hjoin_AB a haA b hb
        · exfalso
          push Not at hallA hallB
          obtain ⟨a₀, ha₀A, hva₀⟩ := hallA
          obtain ⟨b₀, hb₀B, hvb₀⟩ := hallB
          obtain ⟨_, _, _, hlmem, hlc⟩ := (Finset.mem_filter.mp ha₀A).2
          have hstep_ex : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ ¬ G.Adj a₁ a₂ ∧ G.Adj v a₁ ∧ ¬ G.Adj v a₂ := by
            rcases hlc with ⟨_, rfl⟩ | ⟨mid, rfl, hch⟩
            · exact absurd hvx hva₀
            · have hfind : ∀ (p : V) (ms : List V) (q : V), ChainAdj Gᶜ p ms q →
                  p ∈ A → q ∈ A → (∀ z ∈ ms, z ∈ S') → G.Adj v p → ¬ G.Adj v q →
                  ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ ¬ G.Adj a₁ a₂ ∧ G.Adj v a₁ ∧ ¬ G.Adj v a₂ := by
                intro p ms q hch hpA hqA hms hvp hvq
                induction ms generalizing p with
                | nil => exact ⟨p, hpA, q, hqA, hch.1, hch.2, hvp, hvq⟩
                | cons c cs ih' =>
                  have hcS' : c ∈ S' := hms c (List.mem_cons_self ..)
                  have hcA : c ∈ A := Finset.mem_filter.mpr ⟨hcS',
                    reachIn_trans Gᶜ S' (Finset.mem_filter.mp hpA).2 (reachIn_edge Gᶜ S' (hA_sub_S' hpA) hcS' hch.1)⟩
                  by_cases hvc : G.Adj v c
                  · exact ih' c hch.2 hcA (fun z hz => hms z (List.mem_cons_of_mem c hz)) hvc
                  · exact ⟨p, hpA, c, hcA, hch.1.1, hch.1.2, hvp, hvc⟩
              exact hfind x mid a₀ hch hxA ha₀A (fun z hz => hlmem z (List.mem_append_left [a₀] hz)) hvx hva₀
          obtain ⟨a₁, ha₁A, a₂, ha₂A, ha₁₂_ne, ha₁₂_nadj, hva₁, hva₂⟩ := hstep_ex
          have hv_ne_a₁ : v ≠ a₁ := G.ne_of_adj hva₁
          have hv_ne_b₀ : v ≠ b₀ := (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hb₀B).1).symm
          have hv_ne_a₂ : v ≠ a₂ := (Finset.ne_of_mem_erase (hA_sub_S' ha₂A)).symm
          have ha₁_b₀ : G.Adj a₁ b₀ := hjoin_AB a₁ ha₁A b₀ hb₀B
          have hb₀_a₂ : G.Adj b₀ a₂ := (hjoin_AB a₂ ha₂A b₀ hb₀B).symm
          rcases hp4 v a₁ b₀ a₂ hv_ne_a₁ hv_ne_b₀ hv_ne_a₂ (G.ne_of_adj ha₁_b₀) ha₁₂_ne (G.ne_of_adj hb₀_a₂)
              hva₁ ha₁_b₀ hb₀_a₂ with h | h | h
          · exact hvb₀ h
          · exact hva₂ h
          · exact ha₁₂_nadj h

/-- Theorem 20 (MASTER THEOREM 3 — `P_4`-FREE COGRAPH `δ(G) ≥ 3` CLOSURE):
Every finite nonempty `P_4`-free graph (cograph) with `δ(G) ≥ 3` unconditionally contains `C_4`. -/
theorem p4Free_delta_ge_three_has_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : Nonempty V) (hp4 : IsP4Free G) (hmin : ∀ v : V, 3 ≤ G.degree v) :
    HasC4 G := by
  classical
  obtain ⟨v₀⟩ := hne
  let C := Finset.univ.filter (fun u => ReachIn G Finset.univ v₀ u)
  have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, reachIn_refl G Finset.univ (Finset.mem_univ v₀)⟩
  have hC_closed : ∀ u ∈ C, ∀ w : V, G.Adj u w → w ∈ C := by
    intro u hu w huw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      reachIn_trans G Finset.univ (Finset.mem_filter.mp hu).2
        (reachIn_edge G Finset.univ (Finset.mem_univ u) (Finset.mem_univ w) huw)⟩
  have hC_conn : IsConnIn G C := by
    intro u hu w hw
    have hlift : ∀ z ∈ C, ReachIn G C v₀ z := by
      intro z hz
      obtain ⟨_, _, _, _, hlc⟩ := (Finset.mem_filter.mp hz).2
      rcases hlc with ⟨_, rfl⟩ | ⟨mid, rfl, hch⟩
      · exact reachIn_refl G C hv₀C
      · have hmid_in : ∀ (a : V) (ms : List V) (b : V), a ∈ C → ChainAdj G a ms b →
            ∀ x ∈ ms ++ [b], x ∈ C := by
          intro a ms b haC hch'
          induction ms generalizing a with
          | nil =>
            intro x hx; simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
            exact hC_closed a haC x hch'
          | cons c cs ih' =>
            intro x hx; simp only [List.cons_append, List.mem_cons] at hx
            have hcC : c ∈ C := hC_closed a haC c hch'.1
            rcases hx with rfl | hx'
            · exact hcC
            · exact ih' c hcC hch'.2 x hx'
        exact ⟨mid ++ [z], hv₀C, hz, hmid_in v₀ mid z hv₀C hch, Or.inr ⟨mid, rfl, hch⟩⟩
    exact reachIn_trans G C (reachIn_symm G C (hlift u hu)) (hlift w hw)
  have hC_card : 4 ≤ C.card := by
    have hsub : insert v₀ (G.neighborFinset v₀) ⊆ C := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · exact hv₀C
      · exact hC_closed v₀ hv₀C x ((mem_neighborFinset G v₀ x).mp hx')
    have hnotmem : v₀ ∉ G.neighborFinset v₀ := fun h => G.loopless.irrefl v₀ ((mem_neighborFinset G v₀ v₀).mp h)
    have h4 : 4 ≤ (insert v₀ (G.neighborFinset v₀)).card := by
      rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree]
      have := hmin v₀; omega
    exact le_trans h4 (Finset.card_le_card hsub)
  obtain ⟨A, B, hAne, hBne, hdisj, hunion, hjoin⟩ :=
    p4Free_exists_join_partition hp4 C (by omega) hC_conn
  by_cases hA2 : 2 ≤ A.card
  · by_cases hB2 : 2 ≤ B.card
    · obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      have hne_ab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb heq => Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
      exact hasC4_of_four_verts (hne_ab a₁ ha₁ b₁ hb₁) ha₁₂ (hne_ab a₁ ha₁ b₂ hb₂)
        (hne_ab a₂ ha₂ b₁ hb₁).symm hb₁₂ (hne_ab a₂ ha₂ b₂ hb₂)
        (hjoin a₁ ha₁ b₁ hb₁) (hjoin a₂ ha₂ b₁ hb₁).symm
        (hjoin a₂ ha₂ b₂ hb₂) (hjoin a₁ ha₁ b₂ hb₂).symm
    · have hB1 : B.card = 1 := by have := hBne.card_pos; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hB1
      have huB : u ∈ B := by rw [hu]; simp
      obtain ⟨y, hyA⟩ := hAne
      have hyC : y ∈ C := hunion ▸ Finset.mem_union_left B hyA
      have hy_nbs_in_C : G.neighborFinset y ⊆ C := fun w hw => hC_closed y hyC w ((mem_neighborFinset G y w).mp hw)
      have hy_in_A : 2 ≤ ((G.neighborFinset y).erase u).card := by
        have hu_in : u ∈ G.neighborFinset y := (mem_neighborFinset G y u).mpr (hjoin y hyA u huB)
        rw [Finset.card_erase_of_mem hu_in, SimpleGraph.card_neighborFinset_eq_degree]
        have := hmin y; omega
      obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset y).erase u).card)
      have hxA : x ∈ A := by
        have hxC : x ∈ C := hy_nbs_in_C (Finset.mem_of_mem_erase hx)
        rw [← hunion, Finset.mem_union, hu, Finset.mem_singleton] at hxC
        exact hxC.resolve_right (Finset.ne_of_mem_erase hx)
      have hzA : z ∈ A := by
        have hzC : z ∈ C := hy_nbs_in_C (Finset.mem_of_mem_erase hz)
        rw [← hunion, Finset.mem_union, hu, Finset.mem_singleton] at hzC
        exact hzC.resolve_right (Finset.ne_of_mem_erase hz)
      exact clawFree_p3_in_neighborhood_has_c4 (hjoin x hxA u huB).symm (hjoin z hzA u huB).symm
        ((mem_neighborFinset G y x).mp (Finset.mem_of_mem_erase hx)).symm
        ((mem_neighborFinset G y z).mp (Finset.mem_of_mem_erase hz))
        (G.ne_of_adj (hjoin y hyA u huB).symm) hxz
  · have hA1 : A.card = 1 := by have := hAne.card_pos; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hA1
    have huA : u ∈ A := by rw [hu]; simp
    obtain ⟨y, hyB⟩ := hBne
    have hyC : y ∈ C := hunion ▸ Finset.mem_union_right A hyB
    have hy_nbs_in_C : G.neighborFinset y ⊆ C := fun w hw => hC_closed y hyC w ((mem_neighborFinset G y w).mp hw)
    have hy_in_B : 2 ≤ ((G.neighborFinset y).erase u).card := by
      have hu_in : u ∈ G.neighborFinset y := (mem_neighborFinset G y u).mpr (hjoin u huA y hyB).symm
      rw [Finset.card_erase_of_mem hu_in, SimpleGraph.card_neighborFinset_eq_degree]
      have := hmin y; omega
    obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset y).erase u).card)
    have hxB : x ∈ B := by
      have hxC : x ∈ C := hy_nbs_in_C (Finset.mem_of_mem_erase hx)
      rw [← hunion, Finset.mem_union, hu, Finset.mem_singleton] at hxC
      exact hxC.resolve_left (Finset.ne_of_mem_erase hx)
    have hzB : z ∈ B := by
      have hzC : z ∈ C := hy_nbs_in_C (Finset.mem_of_mem_erase hz)
      rw [← hunion, Finset.mem_union, hu, Finset.mem_singleton] at hzC
      exact hzC.resolve_left (Finset.ne_of_mem_erase hz)
    exact clawFree_p3_in_neighborhood_has_c4 (hjoin u huA x hxB) (hjoin u huA z hzB)
      ((mem_neighborFinset G y x).mp (Finset.mem_of_mem_erase hx)).symm
      ((mem_neighborFinset G y z).mp (Finset.mem_of_mem_erase hz))
      (G.ne_of_adj (hjoin u huA y hyB)) hxz

/-- Theorem 21: Every finite nonempty `P_4`-free graph (cograph) with `δ(G) ≥ 3`
unconditionally contains a simple `2^k`-cycle (`k ≥ 2`). -/
theorem p4Free_delta_ge_three_has_pow2_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : Nonempty V) (hp4 : IsP4Free G) (hmin : ∀ v : V, 3 ≤ G.degree v) :
    HasPow2Cycle G :=
  hasPow2Cycle_of_hasC4 (p4Free_delta_ge_three_has_c4 hne hp4 hmin)

end E64Wave10Agent6
