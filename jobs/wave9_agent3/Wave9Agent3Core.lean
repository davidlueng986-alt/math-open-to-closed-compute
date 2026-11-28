import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic

/-!
# Wave 9 Free Agent #3 — Core Definitions & Cayley Word-Cycle Engine (Erdős Problem #64)

Provides:
- Exact Erdős–Gyárfás predicate `HasPower` and girth lower bound `GirthGe`.
- General simple-cycle constructor `isCycle_of_length_ge_three_nodup`.
- Cayley graph `CayleyGraph G S` for any group `G` (finite or infinite) and symmetric `S`.
- Word-walk constructor `wordWalk`, prefix-product list `prefixProds`, simple-cycle criterion
  `hasPower_of_word`, and general girth-half simple-cycle criterion `simple_cycle_of_word_of_girth`.
- Elementary commutator predicate `IsMetabelian G` (every two commutators commute).

Zero `sorry`, zero `native_decide`, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace E64Wave9Agent3
open SimpleGraph

set_option maxHeartbeats 800000

/-- Exact Erdős–Gyárfás predicate: existence of a simple cycle of length `2^k` with `k ≥ 2`. -/
def HasPower {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Girth lower bound: every simple cycle has length at least `g`. -/
def GirthGe {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → g ≤ c.length

/-- A closed walk of length `≥ 3` whose `support.tail` is `Nodup` is a simple cycle. -/
lemma isCycle_of_length_ge_three_nodup {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) :
    p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | @cons _ v _ h q =>
    have hq_path : q.IsPath := Walk.IsPath.mk' (by simpa [Walk.support_cons] using hnodup)
    have hq_len : 2 ≤ q.length := by
      simp only [Walk.length_cons] at hlen
      omega
    have hne_nil : Walk.cons h q ≠ Walk.nil := by simp
    have hnotmem : s(u, v) ∉ q.edges := by
      intro hmem
      cases q with
      | nil => simp at hq_len
      | @cons _ w _ hvw r =>
        simp only [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem_r
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨huv, _⟩ | ⟨huw, _⟩
          · exact G.ne_of_adj h huv
          · subst huw
            have hnodup_q : (v :: u :: r.support.tail).Nodup := by
              simpa [Walk.support_cons] using hnodup
            cases r with
            | nil =>
              simp only [Walk.length_cons, Walk.length_nil] at hq_len
              omega
            | @cons _ z _ huz r' =>
              have hnodup_u : (u :: r'.support).Nodup := by
                have := (List.nodup_cons.mp hnodup_q).2
                simp [Walk.support_cons] at this; exact this
              exact (List.nodup_cons.mp hnodup_u).1 r'.end_mem_support
        · have hv_mem_r : v ∈ r.support := Walk.snd_mem_support_of_mem_edges r hmem_r
          have hnodup_q : (v :: r.support).Nodup := by
            simpa [Walk.support_cons] using hnodup
          exact (List.nodup_cons.mp hnodup_q).1 hv_mem_r
    rw [Walk.isCycle_def]
    refine ⟨Walk.IsTrail.mk ?_, hne_nil, hnodup⟩
    rw [Walk.edges_cons, List.nodup_cons]
    exact ⟨hnotmem, hq_path.isTrail.edges_nodup⟩

lemma walk_append_support_tail {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil p)]

lemma start_not_mem_support_tail_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ _ =>
    have h := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at h
    exact h.1

lemma end_not_mem_reverse_support_tail_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : v ∉ p.reverse.support.tail :=
  start_not_mem_support_tail_of_isPath hp.reverse

lemma mem_support_of_mem_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {x : V} (hx : x ∈ p.support.tail) : x ∈ p.support :=
  List.mem_of_mem_tail hx

lemma mem_support_of_mem_reverse_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {x : V} (hx : x ∈ p.reverse.support.tail) : x ∈ p.support := by
  have h := List.mem_of_mem_tail hx
  rwa [Walk.support_reverse, List.mem_reverse] at h

/-! ### Cayley Graphs & Word-Walk Engine -/

/-- Simple undirected Cayley graph `Cay(G, S)` for any group `G` and symmetric `S ⊆ G \ {1}`. -/
def CayleyGraph (G : Type*) [Group G] (S : Set G)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S) : SimpleGraph G where
  Adj u v := ∃ s ∈ S, v = u * s
  symm := ⟨by
    rintro u v ⟨s, hs, rfl⟩
    exact ⟨s⁻¹, hS_symm s hs, by group⟩⟩
  loopless := ⟨by
    rintro u ⟨s, hs, heq⟩
    have hs1 : s = 1 := by
      have h1 : u * 1 = u * s := by simpa using heq
      exact (mul_left_cancel h1).symm
    exact hS_one (hs1 ▸ hs)⟩

/-- Prefix products `[g, g*s₁, g*s₁*s₂, ..., g*ws.prod]` along a word `ws`. -/
def prefixProds {G : Type*} [Group G] (g : G) : List G → List G
  | [] => [g]
  | s :: ts => g :: prefixProds (g * s) ts

lemma prefixProds_length {G : Type*} [Group G] (g : G) (ws : List G) :
    (prefixProds g ws).length = ws.length + 1 := by
  induction ws generalizing g with
  | nil => simp [prefixProds]
  | cons s ts ih => simp [prefixProds, ih]

/-- Build a walk in `CayleyGraph G S` from a word `ws : List G` of elements of `S`. -/
def wordWalk {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S) :
    ∀ (g : G) (ws : List G), (∀ s ∈ ws, s ∈ S) →
      (CayleyGraph G S hS_symm hS_one).Walk g (g * ws.prod)
  | g, [], _ => Walk.copy Walk.nil rfl (show g = g * ([] : List G).prod by simp)
  | g, s :: ts, hws =>
    Walk.copy
      (Walk.cons
        (show (CayleyGraph G S hS_symm hS_one).Adj g (g * s) from
          ⟨s, hws s (List.mem_cons_self), rfl⟩)
        (wordWalk hS_symm hS_one (g * s) ts (fun x hx => hws x (List.mem_cons_of_mem s hx))))
      rfl
      (show g * s * ts.prod = g * (s :: ts).prod by rw [List.prod_cons, mul_assoc])

lemma wordWalk_length {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (g : G) (ws : List G) (hws : ∀ s ∈ ws, s ∈ S) :
    (wordWalk hS_symm hS_one g ws hws).length = ws.length := by
  induction ws generalizing g with
  | nil => unfold wordWalk; rw [Walk.length_copy, Walk.length_nil, List.length_nil]
  | cons s ts ih => unfold wordWalk; rw [Walk.length_copy, Walk.length_cons, List.length_cons, ih]

lemma wordWalk_support {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (g : G) (ws : List G) (hws : ∀ s ∈ ws, s ∈ S) :
    (wordWalk hS_symm hS_one g ws hws).support = prefixProds g ws := by
  induction ws generalizing g with
  | nil => unfold wordWalk prefixProds; rw [Walk.support_copy, Walk.support_nil]
  | cons s ts ih => unfold wordWalk prefixProds; rw [Walk.support_copy, Walk.support_cons, ih]

/-- Any word `ws` in `S` with `ws.prod = 1`, `ws.length ≥ 3`, and `Nodup` tail of `prefixProds 1 ws`
produces a simple cycle of length `ws.length` in `CayleyGraph G S`. -/
theorem cycle_of_word {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (ws : List G) (hws : ∀ s ∈ ws, s ∈ S)
    (hlen : 3 ≤ ws.length) (hprod : ws.prod = 1)
    (hnodup : (prefixProds (1 : G) ws).tail.Nodup) :
    ∃ c : (CayleyGraph G S hS_symm hS_one).Walk 1 1, c.IsCycle ∧ c.length = ws.length := by
  let c : (CayleyGraph G S hS_symm hS_one).Walk 1 1 :=
    Walk.copy (wordWalk hS_symm hS_one 1 ws hws) rfl (by simp [hprod])
  refine ⟨c, ?_, ?_⟩
  · apply isCycle_of_length_ge_three_nodup
    · simp [c, wordWalk_length, hlen]
    · simp [c, wordWalk_support, hnodup]
  · simp [c, wordWalk_length]

/-- Power-of-two cycle constructor from a word `ws` of length `2^k` (`k ≥ 2`). -/
theorem hasPower_of_word {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (k : ℕ) (hk : 2 ≤ k) (ws : List G) (hws : ∀ s ∈ ws, s ∈ S)
    (hlen : ws.length = 2 ^ k) (hprod : ws.prod = 1)
    (hnodup : (prefixProds (1 : G) ws).tail.Nodup) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  have h3 : 3 ≤ ws.length := by
    rw [hlen]
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  obtain ⟨c, hc, hcl⟩ := cycle_of_word hS_symm hS_one ws hws h3 hprod hnodup
  exact ⟨k, 1, c, hk, hc, hcl.trans hlen⟩

/-- Simple 4-cycle criterion from 4 steps `s1, s2, s3, s4 ∈ S` with `s1*s2*s3*s4 = 1`,
`s1*s2 ≠ 1`, and `s2*s3 ≠ 1`. -/
lemma hasPower_of_c4_word {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    {s1 s2 s3 s4 : G} (h1 : s1 ∈ S) (h2 : s2 ∈ S) (h3 : s3 ∈ S) (h4 : s4 ∈ S)
    (hprod : s1 * s2 * s3 * s4 = 1)
    (h12 : s1 * s2 ≠ 1) (h23 : s2 * s3 ≠ 1) :
    HasPower (CayleyGraph G S hS_symm hS_one) := by
  have hs1 : s1 ≠ 1 := fun h => hS_one (h ▸ h1)
  have hs2 : s2 ≠ 1 := fun h => hS_one (h ▸ h2)
  have hs3 : s3 ≠ 1 := fun h => hS_one (h ▸ h3)
  have hs4 : s4 ≠ 1 := fun h => hS_one (h ▸ h4)
  apply hasPower_of_word hS_symm hS_one 2 (by omega) [s1, s2, s3, s4]
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rfl
  · simpa [mul_assoc] using hprod
  · simp only [prefixProds, one_mul, List.tail_cons, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; exact hs2 (left_eq_mul.mp h)
    · intro h; exact h23 (left_eq_mul.mp (by rw [mul_assoc] at h; exact h))
    · intro h; exact hs1 (by rw [hprod] at h; exact h)
    · intro h; exact hs3 (left_eq_mul.mp h)
    · intro h; exact h12 (by rw [hprod] at h; exact h)
    · intro h; exact hs4 (left_eq_mul.mp h)

/-- Elementary commutator `gcomm x y = x * y * x⁻¹ * y⁻¹`. -/
def gcomm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- Metabelian predicate: every two commutators in `G` commute (`G'' = 1`). -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ x y u v : G, gcomm x y * gcomm u v = gcomm u v * gcomm x y

lemma gcomm_inv {G : Type*} [Group G] (x y : G) : (gcomm x y)⁻¹ = gcomm y x := by
  simp [gcomm]; group

lemma conj_gcomm {G : Type*} [Group G] (g x y : G) :
    g * gcomm x y * g⁻¹ = gcomm (g * x * g⁻¹) (g * y * g⁻¹) := by
  simp [gcomm]; group

/-- Theorem 1 (General Girth-Half Word-Cycle Criterion):
If `ws` is a cyclically reduced word of length `L ≥ 3` in `S` with `ws.prod = 1`, and
`GirthGe (CayleyGraph G S) (L / 2 + 1)`, then `wordWalk 1 ws` is a simple cycle of length `L`. -/
theorem simple_cycle_of_word_of_girth {G : Type*} [Group G] {S : Set G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (ws : List G) (hws : ∀ s ∈ ws, s ∈ S)
    (hlen : 3 ≤ ws.length) (hprod : ws.prod = 1)
    (hred : ∀ (i : ℕ) (hi : i < ws.length),
      ws[i] * ws[(i + 1) % ws.length]'(Nat.mod_lt _ (by omega)) ≠ 1)
    (hgirth : GirthGe (CayleyGraph G S hS_symm hS_one) (ws.length / 2 + 1)) :
    ∃ c : (CayleyGraph G S hS_symm hS_one).Walk 1 1, c.IsCycle ∧ c.length = ws.length := by
  apply cycle_of_word hS_symm hS_one ws hws hlen hprod
  -- Prove (prefixProds 1 ws).tail.Nodup by contradiction via shortest colliding subword
  by_contra hnot
  -- Helper: prefix product at index k ≤ ws.length equals (ws.take k).prod
  have hpref_get : ∀ (g : G) (l : List G) (k : ℕ) (hk : k ≤ l.length),
      (prefixProds g l)[k]'(by rw [prefixProds_length]; omega) = g * (l.take k).prod := by
    intro g l
    induction l generalizing g with
    | nil =>
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0; simp [prefixProds]
    | cons s ts ih =>
      intro k hk
      cases k with
      | zero => simp [prefixProds]
      | succ k' =>
        simp only [prefixProds, List.getElem_cons_succ, List.take_succ_cons, List.prod_cons]
        rw [ih (g * s) k' (by simpa using hk)]
        group
  -- Helper: cyclic shift subword of length d starting at i has product 1 if two prefixes collide
  have hsub_prod : ∀ (a b : ℕ), a < b → b ≤ ws.length →
      (ws.take a).prod = (ws.take b).prod →
      ((ws.drop a).take (b - a)).prod = 1 := by
    intro a b hab hb heq
    have hsplit : ws.take b = ws.take a ++ (ws.drop a).take (b - a) := by
      rw [← List.take_append_drop a (ws.take b)]
      congr 1
      · rw [List.take_take, Nat.min_eq_left (by omega)]
      · rw [List.drop_take]
    rw [hsplit, List.prod_append] at heq
    exact left_eq_mul.mp heq
  -- From ¬(prefixProds 1 ws).tail.Nodup, extract a colliding cyclic subword of length d ∈ [1, L/2]
  have hex_sub : ∃ (d : ℕ), 1 ≤ d ∧ d ≤ ws.length / 2 ∧
      ∃ (sub : List G), sub.length = d ∧ (∀ s ∈ sub, s ∈ S) ∧ sub.prod = 1 ∧
        (∀ (j : ℕ) (hj : j + 1 < sub.length), sub[j] * sub[j + 1] ≠ 1) := by
    rw [List.nodup_iff_injective_getElem] at hnot
    simp only [Function.Injective, not_forall, exists_prop] at hnot
    rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩
    have hne : i ≠ j := fun h => hne (Fin.ext h)
    have hlen_tail : (prefixProds (1 : G) ws).tail.length = ws.length := by
      rw [List.length_tail, prefixProds_length]; omega
    -- WLOG i < j
    have hneq_fin : ∀ (i j : ℕ) (hi : i < (prefixProds (1 : G) ws).tail.length) (hj : j < (prefixProds (1 : G) ws).tail.length),
        (prefixProds (1 : G) ws).tail[i]'hi = (prefixProds (1 : G) ws).tail[j]'hj → i ≠ j →
        ∃ (i' j' : ℕ) (hi' : i' < (prefixProds (1 : G) ws).tail.length) (hj' : j' < (prefixProds (1 : G) ws).tail.length),
          i' < j' ∧ (prefixProds (1 : G) ws).tail[i']'hi' = (prefixProds (1 : G) ws).tail[j']'hj' := by
      intro a b ha hb h hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨a, b, ha, hb, hlt, h⟩
      · exact ⟨b, a, hb, ha, hgt, h.symm⟩
    obtain ⟨i, j, hi, hj, hij, heq⟩ := hneq_fin i j hi hj heq hne
    have hpi : (prefixProds (1 : G) ws).tail[i]'hi = (ws.take (i + 1)).prod := by
      rw [List.getElem_tail, hpref_get 1 ws (i + 1) (by omega), one_mul]
    have hpj : (prefixProds (1 : G) ws).tail[j]'hj = (ws.take (j + 1)).prod := by
      rw [List.getElem_tail, hpref_get 1 ws (j + 1) (by omega), one_mul]
    rw [hpi, hpj] at heq
    by_cases hhalf : j - i ≤ ws.length / 2
    · refine ⟨j - i, by omega, hhalf, (ws.drop (i + 1)).take (j - i), ?_, ?_, ?_, ?_⟩
      · simp; omega
      · intro s hs
        exact hws s (List.mem_of_mem_drop (List.mem_of_mem_take hs))
      · have := hsub_prod (i + 1) (j + 1) (by omega) (by omega) heq
        simpa [Nat.add_sub_add_right] using this
      · intro k hk
        simp only [List.length_take, List.length_drop] at hk
        simp only [List.getElem_take, List.getElem_drop]
        have h1 := hred (i + 1 + k) (by omega)
        have hmod : (i + 1 + k + 1) % ws.length = i + 1 + (k + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa only [hmod] using h1
    · -- Complement arc: ws.drop (j + 1) ++ ws.take (i + 1) has length ws.length - (j - i) ≤ ws.length / 2
      let sub := ws.drop (j + 1) ++ ws.take (i + 1)
      have hsub_len : sub.length = ws.length - (j - i) := by
        simp [sub]; omega
      have hsub_p : sub.prod = 1 := by
        have h1 : (ws.take (j + 1)).prod * (ws.drop (j + 1)).prod = 1 := by
          rw [← List.prod_append, List.take_append_drop, hprod]
        rw [← heq] at h1
        have h2 : (ws.drop (j + 1)).prod * (ws.take (i + 1)).prod = 1 := by
          have := congrArg (fun x => (ws.take (i + 1)).prod⁻¹ * x * (ws.take (i + 1)).prod) h1
          simpa [mul_assoc] using this
        simpa [sub, List.prod_append] using h2
      refine ⟨ws.length - (j - i), by omega, by omega, sub, hsub_len, ?_, hsub_p, ?_⟩
      · intro s hs
        simp only [sub, List.mem_append] at hs
        rcases hs with h | h
        · exact hws s (List.mem_of_mem_drop h)
        · exact hws s (List.mem_of_mem_take h)
      · intro k hk
        have hdj : (ws.drop (j + 1)).length = ws.length - (j + 1) := by simp
        by_cases hk1 : k + 1 < (ws.drop (j + 1)).length
        · have hk0 : k < (ws.drop (j + 1)).length := by omega
          simp only [sub, List.getElem_append_left hk0, List.getElem_append_left hk1, List.getElem_drop]
          have h1 := hred (j + 1 + k) (by omega)
          have hmod : (j + 1 + k + 1) % ws.length = j + 1 + (k + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simpa only [hmod] using h1
        · by_cases hk0 : k < (ws.drop (j + 1)).length
          · -- Boundary crossing: k = ws.length - (j + 1) - 1, so j + 1 + k = ws.length - 1
            have hk_eq : j + 1 + k = ws.length - 1 := by omega
            have hk1_zero : k + 1 - (ws.drop (j + 1)).length = 0 := by omega
            simp only [sub, List.getElem_append_left hk0,
              List.getElem_append_right (Nat.le_of_not_lt hk1), List.getElem_drop,
              List.getElem_take, hk1_zero]
            have hmod : (ws.length - 1 + 1) % ws.length = 0 := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            have h1 := hred (ws.length - 1) (by omega)
            simpa [hk_eq, hmod] using h1
          · -- Both in ws.take (i + 1)
            have hk1_ge : (ws.drop (j + 1)).length ≤ k + 1 := by omega
            simp only [sub, List.getElem_append_right (Nat.le_of_not_lt hk0),
              List.getElem_append_right hk1_ge, List.getElem_take]
            have h1 := hred (k - (ws.drop (j + 1)).length) (by omega)
            have hmod : (k - (ws.drop (j + 1)).length + 1) % ws.length = k + 1 - (ws.drop (j + 1)).length := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simpa only [hmod] using h1
  -- Take minimal d ≥ 1 admitting a non-backtracking word of length d with prod = 1
  classical
  let P : ℕ → Prop := fun d => 1 ≤ d ∧
    ∃ (sub : List G), sub.length = d ∧ (∀ s ∈ sub, s ∈ S) ∧ sub.prod = 1 ∧
      (∀ (j : ℕ) (hj : j + 1 < sub.length), sub[j] * sub[j + 1] ≠ 1)
  have hexP : ∃ d, P d := by
    rcases hex_sub with ⟨d, hd1, _, rest⟩
    exact ⟨d, hd1, rest⟩
  let d₀ := Nat.find hexP
  have hd₀_spec : P d₀ := Nat.find_spec hexP
  have hd₀_le : d₀ ≤ ws.length / 2 := by
    rcases hex_sub with ⟨d, hd1, hdh, rest⟩
    exact le_trans (Nat.find_min' hexP ⟨hd1, rest⟩) hdh
  rcases hd₀_spec with ⟨hd₀_1, sub, hsub_len, hsub_S, hsub_prod, hsub_nb⟩
  -- d₀ cannot be 1 (since 1 ∉ S) or 2 (since sub[0] * sub[1] ≠ 1)
  have hd₀_ge3 : 3 ≤ d₀ := by
    by_contra hlt
    have hcases : d₀ = 1 ∨ d₀ = 2 := by omega
    rcases hcases with h1 | h2
    · cases sub with
      | nil => simp [h1] at hsub_len
      | cons a tl =>
        cases tl with
        | nil =>
          simp at hsub_prod
          exact hS_one (hsub_prod ▸ hsub_S a List.mem_cons_self)
        | cons _ _ => simp [h1] at hsub_len
    · cases sub with
      | nil => simp [h2] at hsub_len
      | cons a tl =>
        cases tl with
        | nil => simp [h2] at hsub_len
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            have hnb := hsub_nb 0 (by omega)
            simp at hnb hsub_prod
            exact hnb hsub_prod
          | cons _ _ => simp [h2] at hsub_len
  -- By minimality of d₀, (prefixProds 1 sub).tail MUST be Nodup!
  have hsub_nodup : (prefixProds (1 : G) sub).tail.Nodup := by
    by_contra hnot2
    rw [List.nodup_iff_injective_getElem] at hnot2
    simp only [Function.Injective, not_forall, exists_prop] at hnot2
    rcases hnot2 with ⟨⟨a, ha⟩, ⟨b, hb⟩, heq, hne⟩
    have hne : a ≠ b := fun h => hne (Fin.ext h)
    have hlt_tail : (prefixProds (1 : G) sub).tail.length = sub.length := by
      rw [List.length_tail, prefixProds_length]; omega
    have hneq_fin2 : ∀ (a b : ℕ) (ha : a < (prefixProds (1 : G) sub).tail.length) (hb : b < (prefixProds (1 : G) sub).tail.length),
        (prefixProds (1 : G) sub).tail[a]'ha = (prefixProds (1 : G) sub).tail[b]'hb → a ≠ b →
        ∃ (a' b' : ℕ) (ha' : a' < (prefixProds (1 : G) sub).tail.length) (hb' : b' < (prefixProds (1 : G) sub).tail.length),
          a' < b' ∧ (prefixProds (1 : G) sub).tail[a']'ha' = (prefixProds (1 : G) sub).tail[b']'hb' := by
      intro x y hx hy h hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨x, y, hx, hy, hlt, h⟩
      · exact ⟨y, x, hy, hx, hgt, h.symm⟩
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hneq_fin2 a b ha hb heq hne
    have hpa : (prefixProds (1 : G) sub).tail[a]'ha = (sub.take (a + 1)).prod := by
      rw [List.getElem_tail, hpref_get 1 sub (a + 1) (by omega), one_mul]
    have hpb : (prefixProds (1 : G) sub).tail[b]'hb = (sub.take (b + 1)).prod := by
      rw [List.getElem_tail, hpref_get 1 sub (b + 1) (by omega), one_mul]
    rw [hpa, hpb] at heq
    have hsplit : sub.take (b + 1) = sub.take (a + 1) ++ (sub.drop (a + 1)).take (b - a) := by
      rw [← List.take_append_drop (a + 1) (sub.take (b + 1))]
      congr 1
      · rw [List.take_take, Nat.min_eq_left (by omega)]
      · rw [List.drop_take]; congr 1; omega
    rw [hsplit, List.prod_append] at heq
    have hsmall_prod : ((sub.drop (a + 1)).take (b - a)).prod = 1 :=
      left_eq_mul.mp heq
    have hsmall_P : P (b - a) := by
      refine ⟨by omega, (sub.drop (a + 1)).take (b - a), ?_, ?_, hsmall_prod, ?_⟩
      · simp; omega
      · intro s hs; exact hsub_S s (List.mem_of_mem_drop (List.mem_of_mem_take hs))
      · intro k hk
        simp only [List.length_take, List.length_drop] at hk
        simp only [List.getElem_take, List.getElem_drop]
        have hnb := hsub_nb (a + 1 + k) (by omega)
        simpa [Nat.add_assoc] using hnb
    have hlt_d0 : b - a < d₀ := by omega
    exact Nat.find_min hexP hlt_d0 hsmall_P
  obtain ⟨c, hc, hcl⟩ := cycle_of_word hS_symm hS_one sub hsub_S (by omega) hsub_prod hsub_nodup
  have hge := hgirth 1 c hc
  omega

end E64Wave9Agent3
