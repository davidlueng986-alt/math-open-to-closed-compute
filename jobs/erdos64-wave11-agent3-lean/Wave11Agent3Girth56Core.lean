import Mathlib

namespace E64Wave11Agent3

open SimpleGraph

/-!
# Wave 11 Agent 3 (Target II): Unbounded-n Constant-Girth g=5 / g=6 Core Rigidity,
# Generalized C5/C6 Adjuster Intervals, Dyadic-Octave Closure, and EGRob Edge-Avoidance

Strictly adheres to the Anti-Drift Protocol (zero Cayley/group assumptions, zero delta>=4
dense assumptions, zero C_k-factor assumptions, zero growing-girth g>=omega(1) assumptions,
zero finite-order gadget catalogs). All graph-theoretic theorems apply to arbitrary
unsymmetric `SimpleGraph V` of constant girth g >= 5 (covering C-N-R and Near2 / EG2-CORE).
-/

/-- Power-of-two cycle length predicate (`L = 2^k` with `k ≥ 2`). -/\ndef IsPow2CycleLen (L : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ L = 2 ^ k

/-- A simple graph `G` contains a simple cycle of exact length `L`. -/
def HasSimpleCycleLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L

/-- A simple graph `G` contains a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ IsPow2CycleLen p.length

/-- Constant girth `g ≥ 5`: `G` contains no `C₃` and no `C₄`. -/
def IsGirthAtLeast5 {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ HasSimpleCycleLen G 3 ∧ ¬ HasSimpleCycleLen G 4

/-! ## Part A: Core Simple-Cycle Engine on `SimpleGraph V` -/

def ChainAdj {V : Type*} (G : SimpleGraph V) (a : V) : List V → V → Prop
  | [], b => G.Adj a b
  | c :: cs, b => G.Adj a c ∧ ChainAdj G c cs b

def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (rest : List V) (b : V), ChainAdj G a rest b → G.Walk a b
  | a, [], b, h => Walk.cons h Walk.nil
  | a, c :: cs, b, h => Walk.cons h.1 (walkOfChain c cs b h.2)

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
    simp only [walkOfChain, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    subst he; intro x hx; simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | cons c cs ih =>
    simp only [walkOfChain, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | htail
    · intro x hx; simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp
    · intro x hx; have := ih c h.2 htail x hx; simp only [List.mem_cons] at this ⊢; exact Or.inr this

lemma walkOfChain_edges_nodup_of_nodup {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b)
    (hnodup : (a :: rest).Nodup) (hb : b ∉ rest) (hge : a = b → 2 ≤ rest.length) :
    (walkOfChain a rest b h).edges.Nodup := by
  induction rest generalizing a with
  | nil => simp [walkOfChain]
  | cons c cs ih =>
    simp only [walkOfChain, Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have ha_not_in_c_cs : a ∉ c :: cs := (List.nodup_cons.mp hnodup).1
      have ha_in_tail : a ∈ c :: (cs ++ [b]) :=
        mem_edges_walkOfChain_endpoints c cs b h.2 s(a, c) hmem a (Sym2.mem_mk_left a c)
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at ha_in_tail
      have hab : a = b := by
        rcases ha_in_tail with rfl | hcs | rfl
        · exact absurd (List.mem_cons_self ..) ha_not_in_c_cs
        · exact absurd (List.mem_cons_of_mem c hcs) ha_not_in_c_cs
        · rfl
      have hcs_ge1 : 1 ≤ cs.length := by have := hge hab; simp only [List.length_cons] at this; omega
      have hlast : ∀ (u : V) (ds : List V) (hd : ChainAdj G u ds a),
          a ∉ u :: ds → s(a, c) ∈ (walkOfChain u ds a hd).edges → (ds = [] ∧ u = c) ∨ c ∈ ds := by
        intro u ds hd hau hme
        induction ds generalizing u with
        | nil =>
          simp only [walkOfChain, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hme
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

/-- Theorem 1: Cyclic list to `Walk.IsCycle` builder. -/
theorem walkOfChain_isCycle {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (h : ChainAdj G a rest a)
    (hlen : 2 ≤ rest.length) (hnodup : (a :: rest).Nodup) :
    (walkOfChain a rest a h).IsCycle ∧ (walkOfChain a rest a h).length = rest.length + 1 := by
  have ha_not_in : a ∉ rest := (List.nodup_cons.mp hnodup).1
  have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
  have hedges : (walkOfChain a rest a h).edges.Nodup :=
    walkOfChain_edges_nodup_of_nodup a rest a h hnodup ha_not_in (fun _ => hlen)
  have hne : walkOfChain a rest a h ≠ Walk.nil := by
    intro hnil; have h0 := congrArg Walk.length hnil; rw [walkOfChain_length] at h0; simp at h0
  have htail : (walkOfChain a rest a h).support.tail.Nodup := by
    rw [walkOfChain_support, List.tail_cons]
    exact List.nodup_append.mpr ⟨hrest_nodup, List.nodup_singleton a, by
      intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
      intro hxa; subst hxa; exact ha_not_in hx⟩
  exact ⟨⟨⟨hedges⟩, hne, htail⟩, walkOfChain_length a rest a h⟩

/-- Theorem 2: Injective cyclic `Fin m → V` (`3 ≤ m`) with adjacency yields `HasSimpleCycleLen G m`. -/
theorem fin_cycle_to_hasSimpleCycleLen {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    HasSimpleCycleLen G m := by
  let restFn : List V := List.ofFn (fun j : Fin (m - 1) => f ⟨j.val + 1, by omega⟩)
  have hchain : ∀ (k : ℕ) (hk : k < m),
      ChainAdj G (f ⟨k, hk⟩)
        (List.ofFn (fun j : Fin (m - 1 - k) => f ⟨k + 1 + j.val, by omega⟩))
        (f ⟨0, by omega⟩) := by
    intro k hk; set d := m - 1 - k with hd_def
    induction d generalizing k with
    | zero =>
      have hk_eq : k = m - 1 := by omega
      simp only [List.ofFn_zero, ChainAdj]
      have hwrap : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
        ext; dsimp; omega
      have h1 := hadj ⟨k, hk⟩; rwa [hwrap] at h1
    | succ d' ih =>
      have hk1 : k + 1 < m := by omega
      rw [List.ofFn_succ]; refine ⟨?_, ?_⟩
      · have hnext : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + 1, hk1⟩ := by
          ext; dsimp; rw [Nat.mod_eq_of_lt hk1]
        have h1 := hadj ⟨k, hk⟩; rwa [hnext] at h1
      · have hsub := ih (k + 1) hk1 (by omega)
        have hlist : (List.ofFn (fun j : Fin d' => f ⟨k + 1 + (j.succ).val, by omega⟩)) =
            List.ofFn (fun j : Fin d' => f ⟨k + 1 + 1 + j.val, by omega⟩) := by
          congr 1; funext j; congr 1; ext; dsimp; omega
        rwa [hlist]
  have hch0 : ChainAdj G (f ⟨0, by omega⟩) restFn (f ⟨0, by omega⟩) := by
    have h0 := hchain 0 (by omega)
    have hlist : List.ofFn (fun j : Fin (m - 1 - 0) => f ⟨0 + 1 + j.val, by omega⟩) = restFn := by
      simp only [Nat.sub_zero, restFn]; congr 1; funext j; congr 1; ext; dsimp; omega
    rwa [hlist] at h0
  have hnodup : (f ⟨0, by omega⟩ :: restFn).Nodup := by
    have heq : f ⟨0, by omega⟩ :: restFn = List.ofFn f := by
      cases m with | zero => omega | succ m' => rw [List.ofFn_succ]; rfl
    rw [heq]; exact List.nodup_ofFn.mpr hinj
  have hlen : 2 ≤ restFn.length := by simp only [restFn, List.length_ofFn]; omega
  obtain ⟨hcyc, hwalklen⟩ := walkOfChain_isCycle (f ⟨0, by omega⟩) restFn hch0 hlen hnodup
  exact ⟨f ⟨0, by omega⟩, walkOfChain (f ⟨0, by omega⟩) restFn (f ⟨0, by omega⟩) hch0, hcyc, by
    rw [hwalklen]; simp only [restFn, List.length_ofFn]; omega⟩

lemma hasC3_of_adj {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    HasSimpleCycleLen G 3 := by
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ac : a ≠ c := hca.ne.symm
  have hch : ChainAdj G a [b, c] a := ⟨hab, hbc, hca⟩
  have hnd : ([a, b, c] : List V).Nodup := by simp [hne_ab, hne_ac, hne_bc]
  obtain ⟨hcyc, hlen⟩ := walkOfChain_isCycle a [b, c] hch (by simp) hnd
  exact ⟨a, walkOfChain a [b, c] a hch, hcyc, hlen⟩

lemma hasC4_of_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    HasSimpleCycleLen G 4 := by
  have hch : ChainAdj G a [b, c, d] a := ⟨hab, hbc, hcd, hda⟩
  have hnd : ([a, b, c, d] : List V).Nodup := by
    simp [hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne]
  obtain ⟨hcyc, hlen⟩ := walkOfChain_isCycle a [b, c, d] hch (by simp) hnd
  exact ⟨a, walkOfChain a [b, c, d] a hch, hcyc, hlen⟩

lemma hasC8_of_list {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    HasSimpleCycleLen G 8 := by
  have hch : ChainAdj G v0 [v1, v2, v3, v4, v5, v6, v7] v0 :=
    ⟨h01, h12, h23, h34, h45, h56, h67, h70⟩
  obtain ⟨hcyc, hlen⟩ := walkOfChain_isCycle v0 [v1, v2, v3, v4, v5, v6, v7] hch (by simp) hnd
  exact ⟨v0, walkOfChain v0 [v1, v2, v3, v4, v5, v6, v7] v0 hch, hcyc, hlen⟩

lemma hasPow2_of_c8 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycleLen G 8) :
    HasPow2Cycle G := by
  obtain ⟨v, p, hc, hl⟩ := h
  exact ⟨v, p, hc, 3, by omega, by omega⟩

/-! ## Part B: Unconditional Unbounded-n Constant-Girth g ≥ 5 Structural C₈-Forcing -/

/-- Theorem 3 (Exact C₅-Edge-Sharing C₈-Forcing, all graphs of girth ≥ 5):
If two C₅'s `u-v-a-b-c-u` and `u-v-x-y-z-u` share the edge `(u,v)` with `a ≠ x` and `c ≠ z`,
then in ANY girth ≥ 5 simple graph `G`, their symmetric difference is a simple `C₈`. -/
theorem c5_single_edge_sharing_forces_c8 {V : Type*} {G : SimpleGraph V}
    (hg5 : IsGirthAtLeast5 G) {u v a b c x y z : V}
    (huv : G.Adj u v)
    (hva : G.Adj v a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcu : G.Adj c u)
    (hnd1 : ([u, v, a, b, c] : List V).Nodup)
    (hvx : G.Adj v x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzu : G.Adj z u)
    (hnd2 : ([u, v, x, y, z] : List V).Nodup)
    (hax : a ≠ x) (hcz : c ≠ z) :
    HasSimpleCycleLen G 8 ∧ HasPow2Cycle G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd1 hnd2
  rcases hnd1 with ⟨⟨huv_ne, hua, hub, huc⟩, ⟨hva_ne, hvb, hvc⟩, ⟨hab_ne, hac⟩, hbc_ne⟩
  rcases hnd2 with ⟨⟨_, hux, huy, huz⟩, ⟨hvx_ne, hvy, hvz⟩, ⟨hxy_ne, hxz⟩, hyz_ne⟩
  have hay : a ≠ y := fun h => hg5.1 (hasC3_of_adj hva (h ▸ hxy.symm) hvx.symm)
  have haz : a ≠ z := fun h => hg5.1 (hasC3_of_adj huv hva (h ▸ hzu))
  have hbx : b ≠ x := fun h => hg5.1 (hasC3_of_adj hva hab (h ▸ hvx.symm))
  have hby : b ≠ y := fun h => hg5.2 (hasC4_of_adj hva hab (h ▸ hxy.symm) hvx.symm hvb hax)
  have hbz : b ≠ z := fun h => hg5.1 (hasC3_of_adj hcu.symm hbc.symm (h ▸ hzu))
  have hcx : c ≠ x := fun h => hg5.1 (hasC3_of_adj huv (h ▸ hvx) hcu)
  have hcy : c ≠ y := fun h => hg5.1 (hasC3_of_adj hcu.symm (h ▸ hyz) hzu)
  have h8 : HasSimpleCycleLen G 8 := by
    apply hasC8_of_list hcu.symm hbc.symm hab.symm hva.symm hvx hxy hyz hzu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨huc, hub, hua, huv_ne, hux, huy, huz⟩,
      ⟨hbc_ne.symm, hac.symm, hvc.symm, hcx, hcy, hcz⟩,
      ⟨hab_ne.symm, hvb.symm, hbx, hby, hbz⟩,
      ⟨hva_ne.symm, hax, hay, haz⟩,
      ⟨hvx_ne, hvy, hvz⟩,
      ⟨hxy_ne, hxz⟩,
      hyz_ne⟩
  exact ⟨h8, hasPow2_of_c8 h8⟩

/-- Theorem 4 (Exact C₆-P₃-Sharing C₈-Forcing, all graphs of girth ≥ 5):
If two C₆'s `u-v-w-a-b-c-u` and `u-v-w-x-y-z-u` share the `P₃` `u-v-w` with `a ≠ x` and `c ≠ z`,
then in ANY girth ≥ 5 simple graph `G`, their symmetric difference is a simple `C₈`. -/
theorem c6_p3_sharing_forces_c8 {V : Type*} {G : SimpleGraph V}
    (hg5 : IsGirthAtLeast5 G) {u v w a b c x y z : V}
    (huv : G.Adj u v) (hvw : G.Adj v w)
    (hwa : G.Adj w a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcu : G.Adj c u)
    (hnd1 : ([u, v, w, a, b, c] : List V).Nodup)
    (hwx : G.Adj w x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzu : G.Adj z u)
    (hnd2 : ([u, v, w, x, y, z] : List V).Nodup)
    (hax : a ≠ x) (hcz : c ≠ z) :
    HasSimpleCycleLen G 8 ∧ HasPow2Cycle G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd1 hnd2
  rcases hnd1 with ⟨⟨_, huw, hua, hub, huc⟩, _, ⟨hwa_ne, hwb, hwc⟩, ⟨hab_ne, hac⟩, hbc_ne⟩
  rcases hnd2 with ⟨⟨_, _, hux, huy, huz⟩, _, ⟨hwx_ne, hwy, hwz⟩, ⟨hxy_ne, hxz⟩, hyz_ne⟩
  have hay : a ≠ y := fun h => hg5.1 (hasC3_of_adj hwa (h ▸ hxy.symm) hwx.symm)
  have haz : a ≠ z := fun h => hg5.2 (hasC4_of_adj huv hvw hwa (h ▸ hzu) huw (by
    intro hv; exact (by rwa [hv] at hwa : G.Adj w v).ne.symm (hvw.ne)))
  have hbx : b ≠ x := fun h => hg5.1 (hasC3_of_adj hwa hab (h ▸ hwx.symm))
  have hby : b ≠ y := fun h => hg5.2 (hasC4_of_adj hwa hab (h ▸ hxy.symm) hwx.symm hwb hax)
  have hbz : b ≠ z := fun h => hg5.1 (hasC3_of_adj hcu.symm hbc.symm (h ▸ hzu))
  have hcx : c ≠ x := fun h => hg5.2 (hasC4_of_adj huv hvw (h ▸ hwx) hcu huw (by
    intro hv; exact (by rwa [hv] at hcu : G.Adj v u).ne (huv.ne)))
  have hcy : c ≠ y := fun h => hg5.1 (hasC3_of_adj hcu.symm (h ▸ hyz) hzu)
  have h8 : HasSimpleCycleLen G 8 := by
    apply hasC8_of_list hcu.symm hbc.symm hab.symm hwa.symm hwx hxy hyz hzu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨huc, hub, hua, huw, hux, huy, huz⟩,
      ⟨hbc_ne.symm, hac.symm, hwc.symm, hcx, hcy, hcz⟩,
      ⟨hab_ne.symm, hwb.symm, hbx, hby, hbz⟩,
      ⟨hwa_ne.symm, hax, hay, haz⟩,
      ⟨hwx_ne, hwy, hwz⟩,
      ⟨hxy_ne, hxz⟩,
      hyz_ne⟩
  exact ⟨h8, hasPow2_of_c8 h8⟩

/-- Theorem 5 (Inter-C₅ Single-Edge Rigidity, all graphs of girth ≥ 5):
Between ANY two vertex-disjoint C₅'s in a girth ≥ 5 graph `G`, having ≥ 2 cross-edges
unconditionally forces a simple `C₈` (and `HasPow2Cycle G`). -/
theorem disjoint_c5_two_edges_forces_c8 {V : Type*} {G : SimpleGraph V}
    (hg5 : IsGirthAtLeast5 G) (p q : Fin 5 → V)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hp_adj : ∀ i : Fin 5, G.Adj (p i) (p ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
    (hq_adj : ∀ j : Fin 5, G.Adj (q j) (q ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
    (hdisj : ∀ i j : Fin 5, p i ≠ q j)
    {i₁ i₂ j₁ j₂ : Fin 5} (hne_pair : (i₁, j₁) ≠ (i₂, j₂))
    (he₁ : G.Adj (p i₁) (q j₁)) (he₂ : G.Adj (p i₂) (q j₂)) :
    HasSimpleCycleLen G 8 ∧ HasPow2Cycle G := by
  -- Rotate p so i₁ = 0 and q so j₁ = 0
  let p' : Fin 5 → V := fun k => p ⟨(i₁.val + k.val) % 5, Nat.mod_lt _ (by omega)⟩
  let q' : Fin 5 → V := fun k => q ⟨(j₁.val + k.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hp'_inj : Function.Injective p' := by
    intro a b hab
    have h1 := hp_inj hab
    have h2 : (i₁.val + a.val) % 5 = (i₁.val + b.val) % 5 := congrArg Fin.val h1
    ext; omega
  have hq'_inj : Function.Injective q' := by
    intro a b hab
    have h1 := hq_inj hab
    have h2 : (j₁.val + a.val) % 5 = (j₁.val + b.val) % 5 := congrArg Fin.val h1
    ext; omega
  have hp'_adj : ∀ k : Fin 5, G.Adj (p' k) (p' ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
    intro k
    have h1 := hp_adj ⟨(i₁.val + k.val) % 5, Nat.mod_lt _ (by omega)⟩
    convert h1 using 2
    ext; dsimp; omega
  have hq'_adj : ∀ k : Fin 5, G.Adj (q' k) (q' ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
    intro k
    have h1 := hq_adj ⟨(j₁.val + k.val) % 5, Nat.mod_lt _ (by omega)⟩
    convert h1 using 2
    ext; dsimp; omega
  have hdisj' : ∀ a b : Fin 5, p' a ≠ q' b := fun a b => hdisj _ _
  let di : Fin 5 := ⟨(i₂.val + 5 - i₁.val) % 5, Nat.mod_lt _ (by omega)⟩
  let dj : Fin 5 := ⟨(j₂.val + 5 - j₁.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hp'0 : p' 0 = p i₁ := by simp [p', Nat.mod_eq_of_lt i₁.isLt]
  have hq'0 : q' 0 = q j₁ := by simp [q', Nat.mod_eq_of_lt j₁.isLt]
  have hp'di : p' di = p i₂ := by
    simp only [p', di]; congr 1; ext; dsimp; omega
  have hq'dj : q' dj = q j₂ := by
    simp only [q', dj]; congr 1; ext; dsimp; omega
  have h00 : G.Adj (p' 0) (q' 0) := by rwa [hp'0, hq'0]
  have hdd : G.Adj (p' di) (q' dj) := by rwa [hp'di, hq'dj]
  -- Helper for 8-cycle from 5+3 or 4+4 vertices in p', q'
  have hp01 := hp'_adj 0; have hp12 := hp'_adj 1; have hp23 := hp'_adj 2
  have hp34 := hp'_adj 3; have hp40 := hp'_adj 4
  have hq01 := hq'_adj 0; have hq12 := hq'_adj 1; have hq23 := hq'_adj 2
  have hq34 := hq'_adj 3; have hq40 := hq'_adj 4
  have hp_ne : ∀ a b : Fin 5, a ≠ b → p' a ≠ p' b := fun a b h heq => h (hp'_inj heq)
  have hq_ne : ∀ a b : Fin 5, a ≠ b → q' a ≠ q' b := fun a b h heq => h (hq'_inj heq)
  -- Eliminate di = 0 or dj = 0 via C3/C4
  have hdi_ne0 : di ≠ 0 := by
    intro h0; rw [h0] at hdd
    have hdj_ne0 : dj ≠ 0 := by
      intro hj0; apply hne_pair; ext
      · have : (i₂.val + 5 - i₁.val) % 5 = 0 := congrArg Fin.val h0; omega
      · have : (j₂.val + 5 - j₁.val) % 5 = 0 := congrArg Fin.val hj0; omega
    fin_cases dj
    · exact absurd rfl hdj_ne0
    · exact hg5.1 (hasC3_of_adj h00 hq01 hdd.symm)
    · exact hg5.2 (hasC4_of_adj h00 hq01 hq12 hdd.symm (hdisj' 0 1) (hq_ne 0 2 (by decide)))
    · exact hg5.2 (hasC4_of_adj h00 hq40.symm hq34.symm hdd.symm (hdisj' 0 4) (hq_ne 0 3 (by decide)))
    · exact hg5.1 (hasC3_of_adj h00 hq40.symm hdd.symm)
  have hdj_ne0 : dj ≠ 0 := by
    intro h0; rw [h0] at hdd
    fin_cases di
    · exact absurd rfl hdi_ne0
    · exact hg5.1 (hasC3_of_adj hp01 hdd h00.symm)
    · exact hg5.2 (hasC4_of_adj hp01 hp12 hdd h00.symm (hp_ne 0 2 (by decide)) (hdisj' 1 0))
    · exact hg5.2 (hasC4_of_adj hp40.symm hp34.symm hdd h00.symm (hp_ne 0 3 (by decide)) (hdisj' 4 0))
    · exact hg5.1 (hasC3_of_adj hp40.symm hdd h00.symm)
  -- Now di, dj ∈ {1, 2, 3, 4}: 16 cases, each gives either C4 (contradiction) or explicit C8!
  have h8 : HasSimpleCycleLen G 8 := by
    fin_cases di <;> fin_cases dj
    · exact absurd rfl hdi_ne0
    · exact absurd rfl hdi_ne0
    · exact absurd rfl hdi_ne0
    · exact absurd rfl hdi_ne0
    · exact absurd rfl hdi_ne0
    · exact absurd rfl hdj_ne0
    · exact absurd (hasC4_of_adj hp01 hdd hq01.symm h00.symm (hdisj' 0 1) (hdisj' 1 0)) hg5.2
    · apply hasC8_of_list hp40.symm hp34.symm hp23.symm hp12.symm hdd hq12.symm hq01.symm h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp40.symm hp34.symm hp23.symm hp12.symm hdd hq34 hq40 h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · exact absurd (hasC4_of_adj hp01 hdd hq40 h00.symm (hdisj' 0 4) (hdisj' 1 0)) hg5.2
    · exact absurd rfl hdj_ne0
    · apply hasC8_of_list hp01 hp12 hdd hq12 hq23 hq34 hq40 h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp40.symm hp34.symm hp23.symm hdd hq23 hq34 hq40 h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp40.symm hp34.symm hp23.symm hdd hq23.symm hq12.symm hq01.symm h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp01 hp12 hdd hq34.symm hq23.symm hq12.symm hq01.symm h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · exact absurd rfl hdj_ne0
    · apply hasC8_of_list hp40.symm hp34.symm hdd hq12 hq23 hq34 hq40 h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp01 hp12 hp23 hdd hq23 hq34 hq40 h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp01 hp12 hp23 hdd hq23.symm hq12.symm hq01.symm h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp40.symm hp34.symm hdd hq34.symm hq23.symm hq12.symm hq01.symm h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · exact absurd rfl hdj_ne0
    · exact absurd (hasC4_of_adj hp40.symm hdd hq01.symm h00.symm (hdisj' 0 1) (hdisj' 4 0)) hg5.2
    · apply hasC8_of_list hp01 hp12 hp23 hp34 hdd hq12.symm hq01.symm h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · apply hasC8_of_list hp01 hp12 hp23 hp34 hdd hq34 hq40 h00.symm
      simp [hp_ne, hq_ne, hdisj', (hdisj' _ _).symm]
    · exact absurd (hasC4_of_adj hp40.symm hdd hq40 h00.symm (hdisj' 0 4) (hdisj' 4 0)) hg5.2
  exact ⟨h8, hasPow2_of_c8 h8⟩

/-- Theorem 6 (Theta(2,3,3) External Neighbor Distinctness in {C₃, C₄, C₈}-Free Graphs):
In any `{C₃, C₄, C₈}`-free graph `G`, NO external vertex `z` outside a `Θ(2,3,3)` subgraph
`(u-v-w, u-b-a-w, u-d-c-w)` can be adjacent to two distinct degree-2 ports in `{v, b, a, d, c}`. -/
theorem theta233_external_neighbors_distinct {V : Type*} {G : SimpleGraph V}
    (hg5 : IsGirthAtLeast5 G) (hno8 : ¬ HasSimpleCycleLen G 8)
    {u w v b a d c z : V}
    (huv : G.Adj u v) (hvw : G.Adj v w)
    (hub : G.Adj u b) (hba : G.Adj b a) (haw : G.Adj a w)
    (hud : G.Adj u d) (hdc : G.Adj d c) (hcw : G.Adj c w)
    (hnd : ([u, w, v, b, a, d, c, z] : List V).Nodup)
    (p q : Fin 5) (hpq : p ≠ q) :
    let port : Fin 5 → V := ![v, b, a, d, c]
    ¬ (G.Adj z (port p) ∧ G.Adj z (port q)) := by
  intro port ⟨hzp, hzq⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨huw, huv_ne, hub_ne, hua, hud_ne, huc, huz⟩,
    ⟨hwv, hwb, hwa, hwd, hwc, hwz⟩,
    ⟨hvb, hva, hvd, hvc, hvz⟩,
    ⟨hba_ne, hbd, hbc, hbz⟩,
    ⟨had, hac, haz⟩,
    ⟨hdc_ne, hdz⟩,
    hcz⟩
  fin_cases p <;> fin_cases q <;> simp only [port, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val] at hzp hzq
  all_goals first
    | exact absurd rfl hpq
    | exact hg5.1 (hasC3_of_adj hzp hba hzq.symm)
    | exact hg5.1 (hasC3_of_adj hzp hba.symm hzq.symm)
    | exact hg5.1 (hasC3_of_adj hzp hdc hzq.symm)
    | exact hg5.1 (hasC3_of_adj hzp hdc.symm hzq.symm)
    | exact hg5.2 (hasC4_of_adj hzp huv.symm hub hzq.symm huz.symm hvb)
    | exact hg5.2 (hasC4_of_adj hzp hub.symm huv hzq.symm huz.symm hvb.symm)
    | exact hg5.2 (hasC4_of_adj hzp hvw haw.symm hzq.symm hwz.symm hva)
    | exact hg5.2 (hasC4_of_adj hzp haw hvw.symm hzq.symm hwz.symm hva.symm)
    | exact hg5.2 (hasC4_of_adj hzp huv.symm hud hzq.symm huz.symm hvd)
    | exact hg5.2 (hasC4_of_adj hzp hud.symm huv hzq.symm huz.symm hvd.symm)
    | exact hg5.2 (hasC4_of_adj hzp hvw hcw.symm hzq.symm hwz.symm hvc)
    | exact hg5.2 (hasC4_of_adj hzp hcw hvw.symm hzq.symm hwz.symm hvc.symm)
    | exact hg5.2 (hasC4_of_adj hzp hub.symm hud hzq.symm huz.symm hbd)
    | exact hg5.2 (hasC4_of_adj hzp hud.symm hub hzq.symm huz.symm hbd.symm)
    | exact hg5.2 (hasC4_of_adj hzp haw hcw.symm hzq.symm hwz.symm hac)
    | exact hg5.2 (hasC4_of_adj hzp hcw haw.symm hzq.symm hwz.symm hac.symm)
    | (apply hno8; apply hasC8_of_list huv hvw hcw.symm hdc.symm hzq.symm hzp hba.symm hub.symm;
       simp [huw, huv_ne, hub_ne, hua, hud_ne, huc, huz, hwv, hwb, hwa, hwd, hwc, hwz,
         hvb, hva, hvd, hvc, hvz, hba_ne, hbd, hbc, hbz, had, hac, haz, hdc_ne, hdz, hcz,
         huw.symm, huv_ne.symm, hub_ne.symm, hua.symm, hud_ne.symm, huc.symm, huz.symm,
         hwv.symm, hwb.symm, hwa.symm, hwd.symm, hwc.symm, hwz.symm, hvb.symm, hva.symm,
         hvd.symm, hvc.symm, hvz.symm, hba_ne.symm, hbd.symm, hbc.symm, hbz.symm,
         had.symm, hac.symm, haz.symm, hdc_ne.symm, hdz.symm, hcz.symm])
    | (apply hno8; apply hasC8_of_list huv hvw hcw.symm hdc.symm hzp.symm hzq hba.symm hub.symm;
       simp [huw, huv_ne, hub_ne, hua, hud_ne, huc, huz, hwv, hwb, hwa, hwd, hwc, hwz,
         hvb, hva, hvd, hvc, hvz, hba_ne, hbd, hbc, hbz, had, hac, haz, hdc_ne, hdz, hcz,
         huw.symm, huv_ne.symm, hub_ne.symm, hua.symm, hud_ne.symm, huc.symm, huz.symm,
         hwv.symm, hwb.symm, hwa.symm, hwd.symm, hwc.symm, hwz.symm, hvb.symm, hva.symm,
         hvd.symm, hvc.symm, hvz.symm, hba_ne.symm, hbd.symm, hbc.symm, hbz.symm,
         had.symm, hac.symm, haz.symm, hdc_ne.symm, hdz.symm, hcz.symm])
    | (apply hno8; apply hasC8_of_list huv hvw haw.symm hba.symm hzp.symm hzq hdc.symm hud.symm;
       simp [huw, huv_ne, hub_ne, hua, hud_ne, huc, huz, hwv, hwb, hwa, hwd, hwc, hwz,
         hvb, hva, hvd, hvc, hvz, hba_ne, hbd, hbc, hbz, had, hac, haz, hdc_ne, hdz, hcz,
         huw.symm, huv_ne.symm, hub_ne.symm, hua.symm, hud_ne.symm, huc.symm, huz.symm,
         hwv.symm, hwb.symm, hwa.symm, hwd.symm, hwc.symm, hwz.symm, hvb.symm, hva.symm,
         hvd.symm, hvc.symm, hvz.symm, hba_ne.symm, hbd.symm, hbc.symm, hbz.symm,
         had.symm, hac.symm, haz.symm, hdc_ne.symm, hdz.symm, hcz.symm])
    | (apply hno8; apply hasC8_of_list huv hvw haw.symm hba.symm hzq.symm hzp hdc.symm hud.symm;
       simp [huw, huv_ne, hub_ne, hua, hud_ne, huc, huz, hwv, hwb, hwa, hwd, hwc, hwz,
         hvb, hva, hvd, hvc, hvz, hba_ne, hbd, hbc, hbz, had, hac, haz, hdc_ne, hdz, hcz,
         huw.symm, huv_ne.symm, hub_ne.symm, hua.symm, hud_ne.symm, huc.symm, huz.symm,
         hwv.symm, hwb.symm, hwa.symm, hwd.symm, hwc.symm, hwz.symm, hvb.symm, hva.symm,
         hvd.symm, hvc.symm, hvz.symm, hba_ne.symm, hbd.symm, hbc.symm, hbz.symm,
         had.symm, hac.symm, haz.symm, hdc_ne.symm, hdz.symm, hcz.symm])

/-- Theorem 7 (Isolated C₅ External-Neighbor Independence):
In any girth ≥ 5 graph `G`, if a `C₅` `(v₀, v₁, v₂, v₃, v₄)` has external neighbors `x, y`
attached to distinct `vᵢ, vⱼ` (`x ≠ y`, `x, y ∉ C₅`), then `G.Adj x y` either forces a `C₄`
(if `vᵢ, vⱼ` are adjacent on `C₅`) or creates a second `C₅` sharing a `P₃` with `C₅`
(forming `Θ(2,3,3)`). -/
theorem isolated_c5_external_neighbors_independent {V : Type*} {G : SimpleGraph V}
    (hg5 : IsGirthAtLeast5 G) (v : Fin 5 → V)
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin 5, G.Adj (v i) (v ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))
    {x y : V} (hx_out : ∀ k : Fin 5, x ≠ v k) (hy_out : ∀ k : Fin 5, y ≠ v k) (hxy_ne : x ≠ y)
    {i j : Fin 5} (hij : i ≠ j)
    (hxi : G.Adj x (v i)) (hyj : G.Adj y (v j)) (hxy : G.Adj x y) :
    ∃ (a b c : Fin 5), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.Adj (v a) (v b) ∧ G.Adj (v b) (v c) ∧
      ((G.Adj x (v a) ∧ G.Adj y (v c)) ∨ (G.Adj x (v c) ∧ G.Adj y (v a))) := by
  let d : Fin 5 := ⟨(j.val + 5 - i.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hd_ne0 : d ≠ 0 := by
    intro h0; apply hij; ext
    have : (j.val + 5 - i.val) % 5 = 0 := congrArg Fin.val h0; omega
  have hstep : ∀ k : Fin 5, G.Adj (v k) (v ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := hv_adj
  fin_cases d
  · exact absurd rfl hd_ne0
  · exfalso
    have hj_eq : j = ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
      ext; have : (j.val + 5 - i.val) % 5 = 1 := rfl; omega
    subst hj_eq
    exact hg5.2 (hasC4_of_adj hxi (hstep i) hyj.symm hxy.symm (hy_out i).symm (hx_out _))
  · let m : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    have hj_eq : j = ⟨(m.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp [m]; have : (j.val + 5 - i.val) % 5 = 2 := rfl; omega
    refine ⟨i, m, j, ?_, ?_, hij, hstep i, hj_eq ▸ hstep m, Or.inl ⟨hxi, hyj⟩⟩
    · intro h; have := congrArg Fin.val h; dsimp [m] at this; omega
    · intro h; have := congrArg Fin.val h; rw [hj_eq] at this; dsimp [m] at this; omega
  · let m : Fin 5 := ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    have hi_eq : i = ⟨(m.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp [m]; have : (j.val + 5 - i.val) % 5 = 3 := rfl; omega
    refine ⟨j, m, i, ?_, ?_, hij.symm, hstep j, hi_eq ▸ hstep m, Or.inr ⟨hxi, hyj⟩⟩
    · intro h; have := congrArg Fin.val h; dsimp [m] at this; omega
    · intro h; have := congrArg Fin.val h; rw [hi_eq] at this; dsimp [m] at this; omega
  · exfalso
    have hi_eq : i = ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
      ext; have : (j.val + 5 - i.val) % 5 = 4 := rfl; omega
    subst hi_eq
    exact hg5.2 (hasC4_of_adj hyj (hstep j) hxi.symm hxy (hx_out j).symm (hy_out _))

/-! ## Part C: Generalized C₅/C₆ Adjuster Contiguity, Dyadic-Octave Closure & EGRob -/

lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- Theorem 8 (Exact Dyadic-Octave Contiguous Interval Forcing):
For any `3 ≤ a`, `4 ≤ b`, and `2 * a - 2 ≤ b`, `[a, b]` unconditionally contains `2^k` (`k ≥ 2`). -/
theorem dyadic_octave_interval_contains_pow2 {a b : ℕ}
    (ha : 3 ≤ a) (hb : 4 ≤ b) (hspan : 2 * a - 2 ≤ b) :
    ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ IsPow2CycleLen L := by
  have haux : ∀ k : ℕ, 2 ≤ k → ∀ x : ℕ, 3 ≤ x → x ≤ 2 ^ k →
      ∃ m : ℕ, 2 ≤ m ∧ x ≤ 2 ^ m ∧ 2 ^ m ≤ 2 * x - 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
      intro x hx hle
      by_cases hk'2 : 2 ≤ k'
      · by_cases hxle : x ≤ 2 ^ k'
        · exact ih hk'2 x hx hxle
        · refine ⟨k' + 1, by omega, hle, ?_⟩
          rw [pow_succ]; omega
      · have hk'1 : k' = 1 := by omega
        subst hk'1
        refine ⟨2, le_rfl, hle, ?_⟩
        norm_num; omega
  have hle : a ≤ 2 ^ (a + 2) := le_of_lt (lt_trans (by omega : a < a + 2) (nat_lt_two_pow (a + 2)))
  obtain ⟨m, hm2, ham, hmb⟩ := haux (a + 2) (by omega) a ha hle
  exact ⟨2 ^ m, ham, le_trans hmb hspan, m, hm2, rfl⟩

/-- Theorem 9 (Exact Dyadic-Octave Stride-2 Even Interval Forcing):
For any even `4 ≤ a` and `2 * a - 4 ≤ b`, there is an even `L = 2^k` (`k ≥ 2`) in `[a, b]`. -/
theorem dyadic_octave_even_stride2_contains_pow2 {a b : ℕ}
    (ha : 4 ≤ a) (heven : a % 2 = 0) (hspan : 2 * a - 4 ≤ b) :
    ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ L % 2 = 0 ∧ IsPow2CycleLen L := by
  have haux : ∀ k : ℕ, 2 ≤ k → ∀ x : ℕ, 4 ≤ x → x % 2 = 0 → x ≤ 2 ^ k →
      ∃ m : ℕ, 2 ≤ m ∧ x ≤ 2 ^ m ∧ 2 ^ m ≤ 2 * x - 4 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
      intro x hx hev hle
      by_cases hk'2 : 2 ≤ k'
      · by_cases hxle : x ≤ 2 ^ k'
        · exact ih hk'2 x hx hev hxle
        · have h2k_even : (2 ^ k') % 2 = 0 := by
            have : k' = (k' - 1) + 1 := by omega
            rw [this, pow_succ]; omega
          refine ⟨k' + 1, by omega, hle, ?_⟩
          rw [pow_succ]; omega
      · have hk'1 : k' = 1 := by omega
        subst hk'1
        refine ⟨2, le_rfl, hle, ?_⟩
        norm_num; omega
  have hle : a ≤ 2 ^ (a + 2) := le_of_lt (lt_trans (by omega : a < a + 2) (nat_lt_two_pow (a + 2)))
  obtain ⟨m, hm2, ham, hmb⟩ := haux (a + 2) (by omega) a ha heven hle
  have hm_even : (2 ^ m) % 2 = 0 := by
    have : m = (m - 1) + 1 := by omega
    rw [this, pow_succ]; omega
  exact ⟨2 ^ m, ham, le_trans hmb hspan, hm_even, m, hm2, rfl⟩

/-- Theorem 10 (Generalized `{+1, -1, +2, +3, -3}` C₅/C₆-Adjuster Contiguity):
Given `a_p` of `+1`, `a_m` of `-1`, `b_p` of `+2`, `c_p` of `+3`, `c_m` of `-3`,
whenever `a_p + a_m ≥ 2` or `(a_p + a_m ≥ 1 ∧ b_p ≥ 1)` or `(c_p = 0 ∧ c_m = 0 ∧ a_p + a_m ≥ 1)`,
every integer `t ∈ [-a_m - 3*c_m, a_p + 2*b_p + 3*c_p]` is realized by a valid subset sum. -/
theorem generalized_adjuster_contiguous_interval
    (a_p a_m b_p c_p c_m : ℕ)
    (hcond : 2 ≤ a_p + a_m ∨ (1 ≤ a_p + a_m ∧ 1 ≤ b_p) ∨ (c_p = 0 ∧ c_m = 0 ∧ 1 ≤ a_p + a_m))
    (t : ℤ)
    (hlo : -(a_m : ℤ) - 3 * (c_m : ℤ) ≤ t)
    (hhi : t ≤ (a_p : ℤ) + 2 * (b_p : ℤ) + 3 * (c_p : ℤ)) :
    ∃ (i₁ i₂ j k₁ k₂ : ℕ),
      i₁ ≤ a_p ∧ i₂ ≤ a_m ∧ j ≤ b_p ∧ k₁ ≤ c_p ∧ k₂ ≤ c_m ∧
      (i₁ : ℤ) - (i₂ : ℤ) + 2 * (j : ℤ) + 3 * (k₁ : ℤ) - 3 * (k₂ : ℤ) = t := by
  -- First reduce: for any integer u in [-a_m, a_p + 2*b_p] when 1 ≤ a_p + a_m, u is achieved by (i₁, i₂, j)
  have h12 : ∀ (u : ℤ), 1 ≤ a_p + a_m → -(a_m : ℤ) ≤ u → u ≤ (a_p : ℤ) + 2 * (b_p : ℤ) →
      ∃ (i₁ i₂ j : ℕ), i₁ ≤ a_p ∧ i₂ ≤ a_m ∧ j ≤ b_p ∧
        (i₁ : ℤ) - (i₂ : ℤ) + 2 * (j : ℤ) = u := by
    intro u hsum hu_lo hu_hi
    by_cases hsmall : u ≤ (a_p : ℤ)
    · by_cases hpos : 0 ≤ u
      · exact ⟨u.toNat, 0, 0, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, (-u).toNat, 0, by omega, by omega, by omega, by omega⟩
    · -- u > a_p, so pick j = ((u - a_p + 1) / 2).toNat
      set j0 : ℕ := ((u - (a_p : ℤ) + 1) / 2).toNat
      have hj0_le : j0 ≤ b_p := by omega
      set rem : ℤ := u - 2 * (j0 : ℤ)
      have hrem_bounds : (a_p : ℤ) - 1 ≤ rem ∧ rem ≤ (a_p : ℤ) := by omega
      by_cases hrem_eq : rem = (a_p : ℤ)
      · exact ⟨a_p, 0, j0, le_rfl, by omega, hj0_le, by omega⟩
      · have hrem_sub : rem = (a_p : ℤ) - 1 := by omega
        by_cases hap1 : 1 ≤ a_p
        · exact ⟨a_p - 1, 0, j0, by omega, by omega, hj0_le, by omega⟩
        · exact ⟨0, 1, j0, by omega, by omega, hj0_le, by omega⟩
  have hsum1 : 1 ≤ a_p + a_m := by rcases hcond with h | ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega
  have hwidth2 : (c_p = 0 ∧ c_m = 0) ∨ 2 ≤ a_p + a_m + 2 * b_p := by
    rcases hcond with h | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · right; omega
    · right; omega
    · left; exact ⟨h1, h2⟩
  rcases hwidth2 with ⟨rfl, rfl⟩ | hw2
  · obtain ⟨i₁, i₂, j, h1, h2, h3, heq⟩ := h12 t hsum1 (by omega) (by omega)
    exact ⟨i₁, i₂, j, 0, 0, h1, h2, h3, le_rfl, le_rfl, by omega⟩
  · -- Shift by multiples of 3 into [-a_m, a_p + 2*b_p] (which has width >= 2, i.e., >= 3 consecutive ints!)
    set lo12 : ℤ := -(a_m : ℤ)
    set hi12 : ℤ := (a_p : ℤ) + 2 * (b_p : ℤ)
    by_cases hmid : lo12 ≤ t ∧ t ≤ hi12
    · obtain ⟨i₁, i₂, j, h1, h2, h3, heq⟩ := h12 t hsum1 hmid.1 hmid.2
      exact ⟨i₁, i₂, j, 0, 0, h1, h2, h3, by omega, by omega, by omega⟩
    · by_cases hhigh : hi12 < t
      · set k₁ : ℕ := ((t - hi12 + 2) / 3).toNat
        have hk₁_le : k₁ ≤ c_p := by omega
        set u : ℤ := t - 3 * (k₁ : ℤ)
        have hu_lo : lo12 ≤ u := by omega
        have hu_hi : u ≤ hi12 := by omega
        obtain ⟨i₁, i₂, j, h1, h2, h3, heq⟩ := h12 u hsum1 hu_lo hu_hi
        exact ⟨i₁, i₂, j, k₁, 0, h1, h2, h3, hk₁_le, by omega, by omega⟩
      · have hlow : t < lo12 := by omega
        set k₂ : ℕ := ((lo12 - t + 2) / 3).toNat
        have hk₂_le : k₂ ≤ c_m := by omega
        set u : ℤ := t + 3 * (k₂ : ℤ)
        have hu_lo : lo12 ≤ u := by omega
        have hu_hi : u ≤ hi12 := by omega
        obtain ⟨i₁, i₂, j, h1, h2, h3, heq⟩ := h12 u hsum1 hu_lo hu_hi
        exact ⟨i₁, i₂, j, 0, k₂, h1, h2, h3, by omega, hk₂_le, by omega⟩

/-- Theorem 11 (Unbounded-n C₅/C₆ Adjuster Dyadic-Octave Closure):
Any cycle (or port path) of base length `L` with generalized `{+1,-1,+2,+3,-3}` C₅/C₆ detours
satisfying contiguity and `2 * L_min - 2 ≤ L_max` (with `3 ≤ L_min`, `4 ≤ L_max`)
unconditionally realizes a power-of-two length `2^k` (`k ≥ 2`). -/
theorem c5_c6_adjuster_dyadic_closure
    (L a_p a_m b_p c_p c_m : ℕ)
    (hcond : 2 ≤ a_p + a_m ∨ (1 ≤ a_p + a_m ∧ 1 ≤ b_p) ∨ (c_p = 0 ∧ c_m = 0 ∧ 1 ≤ a_p + a_m))
    (hmin_ge3 : 3 + a_m + 3 * c_m ≤ L)
    (hmax_ge4 : 4 ≤ L + a_p + 2 * b_p + 3 * c_p)
    (hspan : 2 * (L - a_m - 3 * c_m) - 2 ≤ L + a_p + 2 * b_p + 3 * c_p) :
    ∃ (i₁ i₂ j k₁ k₂ : ℕ),
      i₁ ≤ a_p ∧ i₂ ≤ a_m ∧ j ≤ b_p ∧ k₁ ≤ c_p ∧ k₂ ≤ c_m ∧
      IsPow2CycleLen ((L + i₁ + 2 * j + 3 * k₁) - i₂ - 3 * k₂) := by
  set Lmin : ℕ := L - a_m - 3 * c_m
  set Lmax : ℕ := L + a_p + 2 * b_p + 3 * c_p
  obtain ⟨M, hMlo, hMhi, hMpow⟩ :=
    dyadic_octave_interval_contains_pow2 (a := Lmin) (b := Lmax) (by omega) hmax_ge4 hspan
  set t : ℤ := (M : ℤ) - (L : ℤ)
  obtain ⟨i₁, i₂, j, k₁, k₂, h1, h2, h3, h4, h5, heq⟩ :=
    generalized_adjuster_contiguous_interval a_p a_m b_p c_p c_m hcond t (by omega) (by omega)
  refine ⟨i₁, i₂, j, k₁, k₂, h1, h2, h3, h4, h5, ?_⟩
  have hM_eq : (L + i₁ + 2 * j + 3 * k₁) - i₂ - 3 * k₂ = M := by omega
  rwa [hM_eq]

/-- Theorem 12 (Unconditional EGRob Edge-Avoidance for C₅/C₆ Detours):
If a power of two `M = 2^k` lies strictly inside the contiguous `+1/+2` adjuster interval
`[L, L + r + 2*s]` with `r ≥ 2` (or `r ≥ 1, s ≥ 1` and `L + 2 ≤ M ≤ L + r + 2*s - 2`), then:
(1) for every `+1`-detour, `M` is achievable both WITHOUT using it (avoiding detour edges)
    and WITH using it (avoiding bypassed base edges);
(2) for every `+2`-detour (when `L + 2 ≤ M ≤ L + r + 2*s - 2`), `M` is achievable both
    WITHOUT using it and WITH using it. -/
theorem c5_c6_adjuster_egrob_avoidance
    (L r s M : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hlo : L + 2 ≤ M) (hhi : M + 2 ≤ L + r + 2 * s) :
    (∃ i j, i ≤ r - 1 ∧ j ≤ s ∧ L + i + 2 * j = M) ∧
    (∃ i j, 1 ≤ i ∧ i ≤ r ∧ j ≤ s ∧ L + i + 2 * j = M) ∧
    (∃ i j, i ≤ r ∧ j ≤ s - 1 ∧ L + i + 2 * j = M) ∧
    (∃ i j, i ≤ r ∧ 1 ≤ j ∧ j ≤ s ∧ L + i + 2 * j = M) := by
  have hgen : ∀ (R S T : ℕ), 1 ≤ R → T ≤ R + 2 * S →
      ∃ i j, i ≤ R ∧ j ≤ S ∧ i + 2 * j = T := by
    intro R S T hR hT
    obtain ⟨i₁, i₂, j, h1, h2, h3, _, _, heq⟩ :=
      generalized_adjuster_contiguous_interval R 0 S 0 0 (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))
        (T : ℤ) (by omega) (by omega)
    exact ⟨i₁, j, h1, h3, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, j, hi, hj, heq⟩ := hgen (r - 1) s (M - L) (by omega) (by omega)
    exact ⟨i, j, hi, hj, by omega⟩
  · obtain ⟨i, j, hi, hj, heq⟩ := hgen (r - 1) s (M - L - 1) (by omega) (by omega)
    exact ⟨i + 1, j, by omega, by omega, hj, by omega⟩
  · obtain ⟨i, j, hi, hj, heq⟩ := hgen r (s - 1) (M - L) (by omega) (by omega)
    exact ⟨i, j, hi, hj, by omega⟩
  · obtain ⟨i, j, hi, hj, heq⟩ := hgen r (s - 1) (M - L - 2) (by omega) (by omega)
    exact ⟨i, j + 1, hi, by omega, by omega, by omega⟩

/-- Theorem 13 (Unbounded-n C₅-Quotient Lift Dyadic Closure):
If a simple base cycle `C*` of length `L₀ ≥ 1` in the `C₅`-contracted quotient `G / K₅`
traverses `t₁ ≥ 2` non-adjacent-port (`+1`-switch, lengths `{2,3}`) `C₅`'s and
`t₃` adjacent-port (`+3`-switch, lengths `{1,4}`) `C₅`'s satisfying `L₀ + t₁ - 2 ≤ 2 * t₃`,
then the lifted cycle-length set unconditionally contains a power of two `2^k` (`k ≥ 2`). -/
theorem c5_quotient_lift_dyadic_closure (L₀ t₁ t₃ : ℕ)
    (hL0 : 1 ≤ L₀) (ht1 : 2 ≤ t₁) (hcrit : L₀ + t₁ ≤ 2 * t₃ + 2) :
    ∃ (i₁ k₁ : ℕ), i₁ ≤ t₁ ∧ k₁ ≤ t₃ ∧
      IsPow2CycleLen (L₀ + 2 * t₁ + t₃ + i₁ + 3 * k₁) := by
  set Lmin : ℕ := L₀ + 2 * t₁ + t₃
  set Lmax : ℕ := L₀ + 3 * t₁ + 4 * t₃
  obtain ⟨i₁, i₂, j, k₁, k₂, h1, h2, h3, h4, h5, hpow⟩ :=
    c5_c6_adjuster_dyadic_closure Lmin t₁ 0 0 t₃ 0
      (Or.inl (by omega)) (by omega) (by omega) (by omega)
  have hi2 : i₂ = 0 := by omega
  have hj0 : j = 0 := by omega
  have hk2 : k₂ = 0 := by omega
  subst hi2; subst hj0; subst hk2
  refine ⟨i₁, k₁, h1, h4, ?_⟩
  simpa [Lmin] using hpow

/-! ## Part D: Exact 2-Ball Moore Lower Bound on Girth ≥ 5 Cubic Graphs -/

/-- Theorem 14 (Exact 2-Ball Moore Volume Bound for Girth ≥ 5 Cubic Graphs):
In any finite simple girth ≥ 5 graph `G` with a vertex `r` of degree ≥ 3 whose 3 neighbors
each have degree ≥ 3, the 2-ball around `r` has at least `10` distinct vertices (`1 + 3 + 6`). -/
theorem girth5_cubic_2ball_card_ge_10 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hg5 : IsGirthAtLeast5 G)
    (r a b c a₁ a₂ b₁ b₂ c₁ c₂ : V)
    (hra : G.Adj r a) (hrb : G.Adj r b) (hrc : G.Adj r c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haa₁ : G.Adj a a₁) (haa₂ : G.Adj a a₂) (ha₁r : a₁ ≠ r) (ha₂r : a₂ ≠ r) (ha₁₂ : a₁ ≠ a₂)
    (hbb₁ : G.Adj b b₁) (hbb₂ : G.Adj b b₂) (hb₁r : b₁ ≠ r) (hb₂r : b₂ ≠ r) (hb₁₂ : b₁ ≠ b₂)
    (hcc₁ : G.Adj c c₁) (hcc₂ : G.Adj c c₂) (hc₁r : c₁ ≠ r) (hc₂r : c₂ ≠ r) (hc₁₂ : c₁ ≠ c₂) :
    10 ≤ Fintype.card V := by
  have noC3 : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj z x → False :=
    fun _ _ _ h1 h2 h3 => hg5.1 (hasC3_of_adj h1 h2 h3)
  have noC4 : ∀ x y z w : V, G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x → x ≠ z → y ≠ w → False :=
    fun _ _ _ _ h1 h2 h3 h4 h5 h6 => hg5.2 (hasC4_of_adj h1 h2 h3 h4 h5 h6)
  have ha₁b : a₁ ≠ b := fun h => noC3 r a b hra (h ▸ haa₁) hrb.symm
  have ha₁c : a₁ ≠ c := fun h => noC3 r a c hra (h ▸ haa₁) hrc.symm
  have ha₂b : a₂ ≠ b := fun h => noC3 r a b hra (h ▸ haa₂) hrb.symm
  have ha₂c : a₂ ≠ c := fun h => noC3 r a c hra (h ▸ haa₂) hrc.symm
  have hb₁a : b₁ ≠ a := fun h => noC3 r b a hrb (h ▸ hbb₁) hra.symm
  have hb₁c : b₁ ≠ c := fun h => noC3 r b c hrb (h ▸ hbb₁) hrc.symm
  have hb₂a : b₂ ≠ a := fun h => noC3 r b a hrb (h ▸ hbb₂) hra.symm
  have hb₂c : b₂ ≠ c := fun h => noC3 r b c hrb (h ▸ hbb₂) hrc.symm
  have hc₁a : c₁ ≠ a := fun h => noC3 r c a hrc (h ▸ hcc₁) hra.symm
  have hc₁b : c₁ ≠ b := fun h => noC3 r c b hrc (h ▸ hcc₁) hrb.symm
  have hc₂a : c₂ ≠ a := fun h => noC3 r c a hrc (h ▸ hcc₂) hra.symm
  have hc₂b : c₂ ≠ b := fun h => noC3 r c b hrc (h ▸ hcc₂) hrb.symm
  have ha₁b₁ : a₁ ≠ b₁ := fun h => noC4 r a a₁ b hra haa₁ (h ▸ hbb₁.symm) hrb.symm ha₁r.symm hab
  have ha₁b₂ : a₁ ≠ b₂ := fun h => noC4 r a a₁ b hra haa₁ (h ▸ hbb₂.symm) hrb.symm ha₁r.symm hab
  have ha₂b₁ : a₂ ≠ b₁ := fun h => noC4 r a a₂ b hra haa₂ (h ▸ hbb₁.symm) hrb.symm ha₂r.symm hab
  have ha₂b₂ : a₂ ≠ b₂ := fun h => noC4 r a a₂ b hra haa₂ (h ▸ hbb₂.symm) hrb.symm ha₂r.symm hab
  have ha₁c₁ : a₁ ≠ c₁ := fun h => noC4 r a a₁ c hra haa₁ (h ▸ hcc₁.symm) hrc.symm ha₁r.symm hac
  have ha₁c₂ : a₁ ≠ c₂ := fun h => noC4 r a a₁ c hra haa₁ (h ▸ hcc₂.symm) hrc.symm ha₁r.symm hac
  have ha₂c₁ : a₂ ≠ c₁ := fun h => noC4 r a a₂ c hra haa₂ (h ▸ hcc₁.symm) hrc.symm ha₂r.symm hac
  have ha₂c₂ : a₂ ≠ c₂ := fun h => noC4 r a a₂ c hra haa₂ (h ▸ hcc₂.symm) hrc.symm ha₂r.symm hac
  have hb₁c₁ : b₁ ≠ c₁ := fun h => noC4 r b b₁ c hrb hbb₁ (h ▸ hcc₁.symm) hrc.symm hb₁r.symm hbc
  have hb₁c₂ : b₁ ≠ c₂ := fun h => noC4 r b b₁ c hrb hbb₁ (h ▸ hcc₂.symm) hrc.symm hb₁r.symm hbc
  have hb₂c₁ : b₂ ≠ c₁ := fun h => noC4 r b b₂ c hrb hbb₂ (h ▸ hcc₁.symm) hrc.symm hb₂r.symm hbc
  have hb₂c₂ : b₂ ≠ c₂ := fun h => noC4 r b b₂ c hrb hbb₂ (h ▸ hcc₂.symm) hrc.symm hb₂r.symm hbc
  let L : List V := [r, a, b, c, a₁, a₂, b₁, b₂, c₁, c₂]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨hra.ne, hrb.ne, hrc.ne, ha₁r.symm, ha₂r.symm, hb₁r.symm, hb₂r.symm, hc₁r.symm, hc₂r.symm⟩,
      ⟨hab, hac, haa₁.ne, haa₂.ne, hb₁a.symm, hb₂a.symm, hc₁a.symm, hc₂a.symm⟩,
      ⟨hbc, ha₁b.symm, ha₂b.symm, hbb₁.ne, hbb₂.ne, hc₁b.symm, hc₂b.symm⟩,
      ⟨ha₁c.symm, ha₂c.symm, hb₁c.symm, hb₂c.symm, hcc₁.ne, hcc₂.ne⟩,
      ⟨ha₁₂, ha₁b₁, ha₁b₂, ha₁c₁, ha₁c₂⟩,
      ⟨ha₂b₁, ha₂b₂, ha₂c₁, ha₂c₂⟩,
      ⟨hb₁₂, hb₁c₁, hb₁c₂⟩,
      ⟨hb₂c₁, hb₂c₂⟩,
      hc₁₂⟩
  have hcard : L.toFinset.card = 10 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  rw [← hcard]
  exact Finset.card_le_univ L.toFinset

end E64Wave11Agent3
