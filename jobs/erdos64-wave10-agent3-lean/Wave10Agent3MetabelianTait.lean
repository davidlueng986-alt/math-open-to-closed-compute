import Mathlib

namespace E64Wave10Agent3

open SimpleGraph

/-!
# Wave 10 Agent #3: Complete Unconditional Closure of 3-Involution Metabelian Cayley Graphs,
# Non-Metabelian `(abc)^2 = 1` Cayley & Bipartite Tait-Colored Cubic Graphs,
# and Degree-≥ 4 Metabelian Cayley Graphs (Girth ≥ 7)
-/

/-- Power-of-two predicate for Erdős–Gyárfás (`L = 2^k` with `k ≥ 2`). -/
def IsPow2CycleLen (L : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ L = 2 ^ k

/-- A simple graph `G` contains a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ IsPow2CycleLen p.length

/-- A simple graph `G` contains a simple cycle of exact length `L`. -/
def HasSimpleCycleLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L

/-- A group `G` is metabelian (`G'' = 1`): all elements of `ker(Group.Abelianization.of) = [G, G]` commute. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ x y : G, Group.Abelianization.of x = 1 → Group.Abelianization.of y = 1 → x * y = y * x

/-- Cayley simple graph `Cay(G, S)` for a group `G` and generator set `S`. -/
def cayleyGraph (G : Type*) [Group G] (S : Set G) : SimpleGraph G where
  Adj u v := u ≠ v ∧ (u⁻¹ * v ∈ S ∨ v⁻¹ * u ∈ S)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-! ## Part A: Core Simple-Cycle Engine on `SimpleGraph V` -/

def ChainAdj {V : Type*} (G : SimpleGraph V) (a : V) : List V → V → Prop
  | [], b => G.Adj a b
  | c :: cs, b => G.Adj a c ∧ ChainAdj G c cs b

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
    change e ∈ (Walk.cons (h : G.Adj a b) Walk.nil).edges at he
    simp at he
    subst he; intro x hx; simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | cons c cs ih =>
    simp only [walkOfChain, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | htail
    · intro x hx; simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp
    · intro x hx; have := ih c h.2 htail x hx; exact List.mem_cons_of_mem a this

lemma walkOfChain_edges_nodup_of_nodup {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b)
    (hnodup : (a :: rest).Nodup) (hb : b ∉ rest) (hge : a = b → 2 ≤ rest.length) :
    (walkOfChain a rest b h).edges.Nodup := by
  induction rest generalizing a with
  | nil => change (Walk.cons (h : G.Adj a b) Walk.nil).edges.Nodup; simp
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
      have hcs_ge1 : 1 ≤ cs.length := by have := hge hab; simp only [List.length_cons] at this; omega
      have hlast : ∀ (u : V) (ds : List V) (hd : ChainAdj G u ds a),
          a ∉ u :: ds → s(a, c) ∈ (walkOfChain u ds a hd).edges → (ds = [] ∧ u = c) ∨ c ∈ ds := by
        intro u ds hd hau hme
        induction ds generalizing u with
        | nil =>
          change s(a, c) ∈ (Walk.cons (hd : G.Adj u a) Walk.nil).edges at hme
          simp at hme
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
  exact ⟨⟨⟨⟨hedges⟩, hne⟩, htail⟩, walkOfChain_length a rest a h⟩

/-- Theorem 2: Injective cyclic `Fin m → V` (`3 ≤ m`) with adjacency yields `HasSimpleCycleLen G m`. -/
theorem fin_cycle_to_hasSimpleCycleLen {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    HasSimpleCycleLen G m := by
  let restFn : List V := List.ofFn (fun j : Fin (m - 1) => f ⟨j.val + 1, by omega⟩)
  have hchain : ∀ (d k : ℕ) (hk : k < m) (hd : d = m - 1 - k),
      ChainAdj G (f ⟨k, hk⟩)
        (List.ofFn (fun j : Fin d => f ⟨k + 1 + j.val, by omega⟩))
        (f ⟨0, by omega⟩) := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      simp only [List.ofFn_zero, ChainAdj]
      have hwrap : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
        ext; dsimp; omega
      have h1 := hadj ⟨k, hk⟩; rwa [hwrap] at h1
    | succ d' ih =>
      intro k hk hd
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
    have h0 := hchain (m - 1) 0 (by omega) (by omega)
    have hlist : List.ofFn (fun j : Fin (m - 1) => f ⟨0 + 1 + j.val, by omega⟩) = restFn := by
      simp only [restFn]; congr 1; funext j; congr 1; ext; dsimp; omega
    rwa [hlist] at h0
  have hnodup : (f ⟨0, by omega⟩ :: restFn).Nodup := by
    have heq : f ⟨0, by omega⟩ :: restFn = List.ofFn f := by
      cases m with | zero => omega | succ m' => rw [List.ofFn_succ]; rfl
    rw [heq]; exact List.nodup_ofFn.mpr hinj
  have hlen : 2 ≤ restFn.length := by simp only [restFn, List.length_ofFn]; omega
  obtain ⟨hcyc, hwalklen⟩ := walkOfChain_isCycle (f ⟨0, by omega⟩) restFn hch0 hlen hnodup
  exact ⟨f ⟨0, by omega⟩, walkOfChain (f ⟨0, by omega⟩) restFn (f ⟨0, by omega⟩) hch0, hcyc, by
    rw [hwalklen]; simp only [restFn, List.length_ofFn]; omega⟩

lemma hasPow2_of_c4 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycleLen G 4) : HasPow2Cycle G := by
  obtain ⟨v, p, hc, hl⟩ := h; exact ⟨v, p, hc, 2, le_rfl, by omega⟩

lemma hasPow2_of_c8 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycleLen G 8) : HasPow2Cycle G := by
  obtain ⟨v, p, hc, hl⟩ := h; exact ⟨v, p, hc, 3, by omega, by omega⟩

lemma hasPow2_of_c16 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycleLen G 16) : HasPow2Cycle G := by
  obtain ⟨v, p, hc, hl⟩ := h; exact ⟨v, p, hc, 4, by omega, by omega⟩

/-- General Cayley word-to-simple-cycle engine for any length `m ≥ 3`. -/
lemma cayley_word_isCycle {G : Type*} [Group G] {S : Set G} {m : ℕ} (hm : 3 ≤ m)
    (w : Fin m → G) (hw_mem : ∀ i : Fin m, w i ∈ S)
    (hw_prod : (List.ofFn w).prod = 1)
    (hsub_ne1 : ∀ (i : Fin m) (d : ℕ), 1 ≤ d → d ≤ m / 2 →
      (List.ofFn (fun j : Fin d => w ⟨(i.val + j.val) % m, Nat.mod_lt _ (by omega)⟩)).prod ≠ 1) :
    HasSimpleCycleLen (cayleyGraph G S) m := by
  let subw : ℕ → ℕ → G := fun i d =>
    (List.ofFn (fun j : Fin d => w ⟨(i + j.val) % m, Nat.mod_lt _ (by omega)⟩)).prod
  let p : Fin m → G := fun k => (List.ofFn (fun j : Fin k.val => w ⟨j.val, by omega⟩)).prod
  have hsplit : ∀ (i j : Fin m), i.val < j.val → p j = p i * subw i.val (j.val - i.val) := by
    intro i j hij; simp only [p, subw]; rw [← List.prod_append]; congr 1
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      simp at h1 h2
      by_cases hni : n < i.val
      · simp [List.getElem_append_left, hni]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        congr 1; ext; dsimp
        have : i.val + (n - i.val) = n := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
  have hcomp_split : ∀ (i j : Fin m), i.val < j.val → p i = p j → subw j.val (m - (j.val - i.val)) = 1 := by
    intro i j hij heq
    have h1 : subw i.val (j.val - i.val) = 1 := by
      have hs := hsplit i j hij; rw [← heq] at hs
      exact mul_left_cancel (a := p i) (by simpa using hs.symm)
    have htail : (List.ofFn w) =
        (List.ofFn (fun k : Fin i.val => w ⟨k.val, by omega⟩)) ++
        (List.ofFn (fun k : Fin (j.val - i.val) => w ⟨(i.val + k.val) % m, Nat.mod_lt _ (by omega)⟩)) ++
        (List.ofFn (fun k : Fin (m - j.val) => w ⟨(j.val + k.val) % m, Nat.mod_lt _ (by omega)⟩)) := by
      apply List.ext_getElem
      · simp; omega
      · intro n h1' h2'
        simp only [List.length_ofFn, List.length_append] at h1' h2'
        by_cases hni : n < i.val
        · simp [List.getElem_append_left, hni]
        · by_cases hnj : n < j.val
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; ext; dsimp
            have : i.val + (n - i.val) = n := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]; congr 1; ext; dsimp
            have : j.val + (n - (i.val + (j.val - i.val))) = n := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
    have hprod_split : p i * subw i.val (j.val - i.val) *
        (List.ofFn (fun k : Fin (m - j.val) => w ⟨(j.val + k.val) % m, Nat.mod_lt _ (by omega)⟩)).prod = 1 := by
      rw [← hw_prod, htail, List.prod_append, List.prod_append]
    rw [h1, mul_one] at hprod_split
    have hwrap : subw j.val (m - (j.val - i.val)) =
        (List.ofFn (fun k : Fin (m - j.val) => w ⟨(j.val + k.val) % m, Nat.mod_lt _ (by omega)⟩)).prod * p i := by
      simp only [subw, p]; rw [← List.prod_append]; congr 1
      apply List.ext_getElem
      · simp; omega
      · intro n h1' h2'
        simp at h1' h2'
        by_cases hnj : n < m - j.val
        · simp [List.getElem_append_left, hnj]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; ext; dsimp; omega
    rw [hwrap, eq_inv_of_mul_eq_one_right hprod_split, inv_mul_cancel]
  have hinj : Function.Injective p := by
    intro i j hij; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · by_cases hle : j.val - i.val ≤ m / 2
      · have hs := hsplit i j hlt; rw [← hij] at hs
        exact hsub_ne1 i (j.val - i.val) (by omega) hle (mul_left_cancel (a := p i) (by simpa using hs.symm))
      · exact hsub_ne1 j (m - (j.val - i.val)) (by omega) (by omega) (hcomp_split i j hlt hij)
    · by_cases hle : i.val - j.val ≤ m / 2
      · have hs := hsplit j i hgt; rw [hij] at hs
        exact hsub_ne1 j (i.val - j.val) (by omega) hle (mul_left_cancel (a := p j) (by simpa using hs.symm))
      · exact hsub_ne1 i (m - (i.val - j.val)) (by omega) (by omega) (hcomp_split j i hgt hij.symm)
  have hadj : ∀ i : Fin m,
      (cayleyGraph G S).Adj (p i) (p ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hw_ne1 : w i ≠ 1 := by
      have := hsub_ne1 i 1 le_rfl (by omega)
      simpa [List.ofFn_succ, Nat.mod_eq_of_lt i.isLt] using this
    by_cases him : i.val < m - 1
    · have hnext : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, by omega⟩ := by
        ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
      rw [hnext]
      have hstep : p ⟨i.val + 1, by omega⟩ = p i * w i := by
        simp only [p]; rw [List.ofFn_succ', List.prod_concat]; rfl
      rw [hstep]
      refine ⟨fun h => hw_ne1 (mul_left_cancel (a := p i) (by simpa using h.symm)), Or.inl ?_⟩
      simpa [mul_assoc] using hw_mem i
    · have hm0 : m - 1 < m := by omega
      have hi_eq : i = ⟨m - 1, hm0⟩ := by ext; dsimp; omega
      rw [hi_eq] at hw_ne1 ⊢
      have hwrap : (⟨((⟨m - 1, hm0⟩ : Fin m).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
        ext; dsimp; have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self]
      rw [hwrap]
      have hp0 : p ⟨0, by omega⟩ = 1 := by simp [p]
      have hplast : p ⟨m - 1, hm0⟩ * w ⟨m - 1, hm0⟩ = 1 := by
        have hlist : List.ofFn w =
            (List.ofFn (fun j : Fin (m - 1) => w ⟨j.val, by omega⟩)) ++ [w ⟨m - 1, hm0⟩] := by
          cases m with
          | zero => omega
          | succ m' =>
            rw [List.ofFn_succ', List.concat_eq_append]
            congr 1
            · rfl
            · congr 1; congr 1; exact Fin.ext (by dsimp; omega)
        rw [← hw_prod, hlist, List.prod_append, List.prod_singleton]
      rw [hp0]
      refine ⟨fun h => hw_ne1 (by rw [← hplast, h, one_mul]), Or.inl ?_⟩
      have heq : (p ⟨m - 1, hm0⟩)⁻¹ * 1 = w ⟨m - 1, hm0⟩ := by
        rw [mul_one, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_left hplast
      rw [heq]; exact hw_mem ⟨m - 1, hm0⟩
  exact fin_cycle_to_hasSimpleCycleLen hm p hinj hadj

/-- Theorem 3: Unconditional non-backtracking 4-word simple cycle. -/
theorem cayley_word4_isCycle {G : Type*} [Group G] {S : Set G}
    {s₀ s₁ s₂ s₃ : G}
    (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hs₃ : s₃ ∈ S)
    (hne₀ : s₀ ≠ 1) (hne₁ : s₁ ≠ 1) (hne₂ : s₂ ≠ 1) (hne₃ : s₃ ≠ 1)
    (hnb₀₁ : s₀ * s₁ ≠ 1) (hnb₁₂ : s₁ * s₂ ≠ 1)
    (hprod : s₀ * s₁ * s₂ * s₃ = 1) :
    HasSimpleCycleLen (cayleyGraph G S) 4 := by
  let w : Fin 4 → G := ![s₀, s₁, s₂, s₃]
  have hnb₂₃ : s₂ * s₃ ≠ 1 := by
    intro h; apply hnb₀₁
    calc s₀ * s₁ = s₀ * s₁ * (s₂ * s₃) := by rw [h, mul_one]
    _ = 1 := by simpa [mul_assoc] using hprod
  have hnb₃₀ : s₃ * s₀ ≠ 1 := by
    intro h; apply hnb₁₂
    have hcomp : s₃ * (s₀ * s₁ * s₂) = 1 := by
      have := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hprod : (s₀ * s₁ * s₂) * s₃ = 1)
      rw [this, inv_mul_cancel]
    calc s₁ * s₂ = (s₃ * s₀) * (s₁ * s₂) := by rw [h, one_mul]
    _ = s₃ * (s₀ * s₁ * s₂) := by group
    _ = 1 := hcomp
  refine cayley_word_isCycle (by omega) w (fun i => by fin_cases i <;> simp [w, hs₀, hs₁, hs₂, hs₃])
    (by simpa [w, List.ofFn_succ, mul_assoc] using hprod) ?_
  intro i d hd1 hd2
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl
  · fin_cases i <;> simp [w, hne₀, hne₁, hne₂, hne₃]
  · fin_cases i <;> simp [w, hnb₀₁, hnb₁₂, hnb₂₃, hnb₃₀]

/-- Theorem 4: Universal length-8 Cayley word-to-simple-cycle builder. -/
theorem cayley_word8_isCycle {G : Type*} [Group G] {S : Set G}
    (w : Fin 8 → G) (hw_mem : ∀ i : Fin 8, w i ∈ S)
    (hw_prod : w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6 * w 7 = 1)
    (hsub_ne1 : ∀ (i : Fin 8) (d : ℕ), 1 ≤ d → d ≤ 4 →
      (List.ofFn (fun j : Fin d => w ⟨(i.val + j.val) % 8, Nat.mod_lt _ (by omega)⟩)).prod ≠ 1) :
    HasSimpleCycleLen (cayleyGraph G S) 8 :=
  cayley_word_isCycle (by omega) w hw_mem (by simpa [List.ofFn_succ, mul_assoc] using hw_prod) hsub_ne1

/-- Theorem 5: Universal length-16 Cayley word-to-simple-cycle builder. -/
theorem cayley_word16_isCycle {G : Type*} [Group G] {S : Set G}
    (w : Fin 16 → G) (hw_mem : ∀ i : Fin 16, w i ∈ S)
    (hw_prod : w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6 * w 7 *
      w 8 * w 9 * w 10 * w 11 * w 12 * w 13 * w 14 * w 15 = 1)
    (hsub_ne1 : ∀ (i : Fin 16) (d : ℕ), 1 ≤ d → d ≤ 8 →
      (List.ofFn (fun j : Fin d => w ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod ≠ 1) :
    HasSimpleCycleLen (cayleyGraph G S) 16 :=
  cayley_word_isCycle (by omega) w hw_mem (by simpa [List.ofFn_succ, mul_assoc] using hw_prod) hsub_ne1

/-- Theorem 6: 3-involution no-`C₃` from no-`C₄`. -/
theorem three_involution_no_abc_eq_one {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (hno4 : ¬ HasSimpleCycleLen (cayleyGraph G {a, b, c}) 4) :
    a * b * c ≠ 1 := by
  intro habc
  have hab_eq_c : a * b = c := by
    calc a * b = a * b * (c * c) := by rw [hc2, mul_one]
    _ = (a * b * c) * c := by group
    _ = c := by rw [habc, one_mul]
  have hab_eq_ba : a * b = b * a := by
    calc a * b = c := hab_eq_c
    _ = c⁻¹ := eq_inv_of_mul_eq_one_left hc2
    _ = (a * b)⁻¹ := by rw [← hab_eq_c]
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [← eq_inv_of_mul_eq_one_left hb2, ← eq_inv_of_mul_eq_one_left ha2]
  have h4 : a * b * a * b = 1 := by
    calc a * b * a * b = (a * b) * (b * a) := by rw [mul_assoc, ← hab_eq_ba, mul_assoc]
    _ = a * (b * b) * a := by group
    _ = 1 := by rw [hb2, mul_one, ha2]
  have hnb : a * b ≠ 1 := by
    intro h; apply hab
    calc a = a * (b * b) := by rw [hb2, mul_one]
    _ = (a * b) * b := by rw [mul_assoc]
    _ = b := by rw [h, one_mul]
  exact hno4 (cayley_word4_isCycle (by simp) (by simp) (by simp) (by simp) ha1 hb1 ha1 hb1 hnb (by rwa [← hab_eq_ba]) h4)

/-- Theorem 7: Every non-backtracking length-8 closed word in 3 distinct involutions yields `C₄ ∨ C₈`. -/
theorem three_involution_word8_has_c4_or_c8 {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : Fin 8 → G)
    (hw_mem : ∀ i : Fin 8, w i = a ∨ w i = b ∨ w i = c)
    (hw_nb : ∀ i : Fin 8, w i ≠ w ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩)
    (hw_prod : w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6 * w 7 = 1) :
    HasSimpleCycleLen (cayleyGraph G {a, b, c}) 4 ∨
    HasSimpleCycleLen (cayleyGraph G {a, b, c}) 8 := by
  by_cases h4 : HasSimpleCycleLen (cayleyGraph G {a, b, c}) 4
  · exact Or.inl h4
  · right
    have hinv : ∀ x : G, (x = a ∨ x = b ∨ x = c) → x * x = 1 := by rintro x (h | h | h) <;> rw [h] <;> assumption
    have hne1 : ∀ x : G, (x = a ∨ x = b ∨ x = c) → x ≠ 1 := by rintro x (h | h | h) <;> rw [h] <;> assumption
    have hmul_ne1 : ∀ x y : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → x ≠ y → x * y ≠ 1 := by
      intro x y hx hy hxy hmul; apply hxy
      calc x = x * (y * y) := by rw [hinv y hy, mul_one]
      _ = (x * y) * y := by rw [mul_assoc]
      _ = y := by rw [hmul, one_mul]
    have hlen3_ne1 : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
        (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x * y * z ≠ 1 := by
      intro x y z hx hy hz hxy hyz hxyz
      by_cases hxz : x = z
      · subst hxz
        exact hne1 y hy (by
          calc y = (x * x) * y * (x * x) := by rw [hinv x hx, one_mul, mul_one]
          _ = x * (x * y * x) * x := by group
          _ = 1 := by rw [hxyz, mul_one, hinv x hx])
      · rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          rcases hz with hz | hz | hz <;>
          (rw [hx, hy, hz] at hxy hyz hxz hxyz; try (exact hxy rfl); try (exact hyz rfl); try (exact hxz rfl))
        · exact three_involution_no_abc_eq_one ha2 hb2 hc2 ha1 hb1 hab h4 hxyz
        · have hs : ({a, c, b} : Set G) = {a, b, c} := by ext u; simp; tauto
          exact three_involution_no_abc_eq_one ha2 hc2 hb2 ha1 hc1 hac (by rwa [hs]) hxyz
        · have hs : ({b, a, c} : Set G) = {a, b, c} := by ext u; simp; tauto
          exact three_involution_no_abc_eq_one hb2 ha2 hc2 hb1 ha1 hab.symm (by rwa [hs]) hxyz
        · have hs : ({b, c, a} : Set G) = {a, b, c} := by ext u; simp; tauto
          exact three_involution_no_abc_eq_one hb2 hc2 ha2 hb1 hc1 hbc (by rwa [hs]) hxyz
        · have hs : ({c, a, b} : Set G) = {a, b, c} := by ext u; simp; tauto
          exact three_involution_no_abc_eq_one hc2 ha2 hb2 hc1 ha1 hac.symm (by rwa [hs]) hxyz
        · have hs : ({c, b, a} : Set G) = {a, b, c} := by ext u; simp; tauto
          exact three_involution_no_abc_eq_one hc2 hb2 ha2 hc1 hb1 hbc.symm (by rwa [hs]) hxyz
    refine cayley_word8_isCycle w (fun j => by rcases hw_mem j with h | h | h <;> simp [h]) hw_prod ?_
    intro i d hd1 hd4
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      exact hne1 _ (hw_mem i)
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      exact hmul_ne1 _ _ (hw_mem i) (hw_mem _) (hw_nb i)
    · set i1 : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
      set i2 : Fin 8 := ⟨(i.val + 2) % 8, Nat.mod_lt _ (by omega)⟩
      have h12 : (⟨(i1.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i2 := by ext; dsimp [i1, i2]; omega
      have hnb12 := hw_nb i1; rw [h12] at hnb12
      have h3eq : (List.ofFn (fun j : Fin 3 => w ⟨(i.val + j.val) % 8, Nat.mod_lt _ (by omega)⟩)).prod =
          w i * w i1 * w i2 := by simp [i1, i2, List.ofFn_succ, mul_assoc, Nat.mod_eq_of_lt i.isLt]
      rw [h3eq]; exact hlen3_ne1 _ _ _ (hw_mem i) (hw_mem i1) (hw_mem i2) (hw_nb i) hnb12
    · set i1 : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
      set i2 : Fin 8 := ⟨(i.val + 2) % 8, Nat.mod_lt _ (by omega)⟩
      set i3 : Fin 8 := ⟨(i.val + 3) % 8, Nat.mod_lt _ (by omega)⟩
      have h12 : (⟨(i1.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i2 := by ext; dsimp [i1, i2]; omega
      have hnb12 := hw_nb i1; rw [h12] at hnb12
      have h4eq : (List.ofFn (fun j : Fin 4 => w ⟨(i.val + j.val) % 8, Nat.mod_lt _ (by omega)⟩)).prod =
          w i * w i1 * w i2 * w i3 := by simp [i1, i2, i3, List.ofFn_succ, mul_assoc, Nat.mod_eq_of_lt i.isLt]
      rw [h4eq]; intro hprod4
      have hmem : ∀ j : Fin 8, w j ∈ ({a, b, c} : Set G) := fun j => by rcases hw_mem j with h | h | h <;> simp [h]
      exact h4 (cayley_word4_isCycle (hmem i) (hmem i1) (hmem i2) (hmem i3)
        (hne1 _ (hw_mem i)) (hne1 _ (hw_mem i1)) (hne1 _ (hw_mem i2)) (hne1 _ (hw_mem i3))
        (hmul_ne1 _ _ (hw_mem i) (hw_mem i1) (hw_nb i))
        (hmul_ne1 _ _ (hw_mem i1) (hw_mem i2) hnb12) hprod4)

/-! ## Part B: Universal Non-Metabelian `(abc)^2 = 1` Closure (Cayley & Non-Cayley Tait) -/

/-- Theorem 8: Under `a^2 = b^2 = c^2 = (abc)^2 = 1`, `a * b` and `b * c` commute. -/
theorem abc2_even_generators_commute {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (habc2 : a * b * c * (a * b * c) = 1) :
    Commute (a * b) (b * c) := by
  have habc_eq : a * b * c = c * b * a := by
    have hinv : (a * b * c)⁻¹ = a * b * c := (eq_inv_of_mul_eq_one_left habc2).symm
    rw [← hinv, mul_inv_rev, mul_inv_rev,
        ← eq_inv_of_mul_eq_one_left ha2, ← eq_inv_of_mul_eq_one_left hb2,
        ← eq_inv_of_mul_eq_one_left hc2, mul_assoc]
  show (a * b) * (b * c) = (b * c) * (a * b)
  calc (a * b) * (b * c) = a * (b * b) * c := by group
  _ = a * c := by rw [hb2, mul_one]
  _ = b * (c * (c * b * a) * c) := by
      calc a * c = (b * b) * a * c := by rw [hb2, one_mul]
      _ = b * ((c * c) * b * a * c) := by rw [hc2, one_mul]; group
      _ = b * (c * (c * b * a) * c) := by group
  _ = b * (c * (a * b * c) * c) := by rw [← habc_eq]
  _ = b * c * a * b * (c * c) := by group
  _ = (b * c) * (a * b) := by rw [hc2, mul_one, mul_assoc]

lemma commute_zpow_mul {G : Type*} [Group G] {x y : G} (hxy : Commute x y) (d1 e1 d2 e2 : ℤ) :
    (x ^ d1 * y ^ e1) * (x ^ d2 * y ^ e2) = x ^ (d1 + d2) * y ^ (e1 + e2) := by
  have h1 : Commute (y ^ e1) (x ^ d2) := (hxy.symm.zpow_left e1).zpow_right d2
  calc (x ^ d1 * y ^ e1) * (x ^ d2 * y ^ e2) = x ^ d1 * (y ^ e1 * x ^ d2) * y ^ e2 := by group
  _ = x ^ d1 * (x ^ d2 * y ^ e1) * y ^ e2 := by rw [h1.eq]
  _ = (x ^ d1 * x ^ d2) * (y ^ e1 * y ^ e2) := by group
  _ = x ^ (d1 + d2) * y ^ (e1 + e2) := by rw [← zpow_add, ← zpow_add]

def gen4 {G : Type*} [Group G] (x y : G) : Fin 4 → G
  | 0 => x
  | 1 => x⁻¹
  | 2 => y
  | 3 => y⁻¹

lemma commute_list_prod {G : Type*} [Group G] {x y : G} (hxy : Commute x y) (L : List (Fin 4)) :
    (L.map (gen4 x y)).prod =
      x ^ ((L.count 0 : ℤ) - (L.count 1 : ℤ)) * y ^ ((L.count 2 : ℤ) - (L.count 3 : ℤ)) := by
  induction L with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    fin_cases u
    · have h0 : ((⟨0, by omega⟩ :: us).count 0 : ℤ) - ((⟨0, by omega⟩ :: us).count 1 : ℤ) =
          1 + ((us.count 0 : ℤ) - (us.count 1 : ℤ)) := by simp; omega
      have h2 : ((⟨0, by omega⟩ :: us).count 2 : ℤ) - ((⟨0, by omega⟩ :: us).count 3 : ℤ) =
          0 + ((us.count 2 : ℤ) - (us.count 3 : ℤ)) := by simp
      have h1 : gen4 x y ⟨0, by omega⟩ = x ^ (1 : ℤ) * y ^ (0 : ℤ) := by simp [gen4]
      rw [h1, commute_zpow_mul hxy, h0, h2]
    · have h0 : ((⟨1, by omega⟩ :: us).count 0 : ℤ) - ((⟨1, by omega⟩ :: us).count 1 : ℤ) =
          -1 + ((us.count 0 : ℤ) - (us.count 1 : ℤ)) := by simp; omega
      have h2 : ((⟨1, by omega⟩ :: us).count 2 : ℤ) - ((⟨1, by omega⟩ :: us).count 3 : ℤ) =
          0 + ((us.count 2 : ℤ) - (us.count 3 : ℤ)) := by simp
      have h1 : gen4 x y ⟨1, by omega⟩ = x ^ (-1 : ℤ) * y ^ (0 : ℤ) := by simp [gen4]
      rw [h1, commute_zpow_mul hxy, h0, h2]
    · have h0 : ((⟨2, by omega⟩ :: us).count 0 : ℤ) - ((⟨2, by omega⟩ :: us).count 1 : ℤ) =
          0 + ((us.count 0 : ℤ) - (us.count 1 : ℤ)) := by simp
      have h2 : ((⟨2, by omega⟩ :: us).count 2 : ℤ) - ((⟨2, by omega⟩ :: us).count 3 : ℤ) =
          1 + ((us.count 2 : ℤ) - (us.count 3 : ℤ)) := by simp; omega
      have h1 : gen4 x y ⟨2, by omega⟩ = x ^ (0 : ℤ) * y ^ (1 : ℤ) := by simp [gen4]
      rw [h1, commute_zpow_mul hxy, h0, h2]
    · have h0 : ((⟨3, by omega⟩ :: us).count 0 : ℤ) - ((⟨3, by omega⟩ :: us).count 1 : ℤ) =
          0 + ((us.count 0 : ℤ) - (us.count 1 : ℤ)) := by simp
      have h2 : ((⟨3, by omega⟩ :: us).count 2 : ℤ) - ((⟨3, by omega⟩ :: us).count 3 : ℤ) =
          -1 + ((us.count 2 : ℤ) - (us.count 3 : ℤ)) := by simp; omega
      have h1 : gen4 x y ⟨3, by omega⟩ = x ^ (0 : ℤ) * y ^ (-1 : ℤ) := by simp [gen4]
      rw [h1, commute_zpow_mul hxy, h0, h2]

lemma abc2_ba_eq {G : Type*} [Group G] {a b : G} (ha2 : a * a = 1) (hb2 : b * b = 1) :
    b * a = (a * b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by calc b * a * (a * b) = b * (a * a) * b := by group
    _ = 1 := by rw [ha2, mul_one, hb2])

lemma abc2_ac_eq {G : Type*} [Group G] {a b c : G} (hb2 : b * b = 1) :
    a * c = (a * b) * (b * c) := by
  calc a * c = a * (b * b) * c := by rw [hb2, mul_one]
  _ = (a * b) * (b * c) := by group

lemma abc2_ca_eq {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) (hxy : Commute (a * b) (b * c)) :
    c * a = (a * b)⁻¹ * (b * c)⁻¹ := by
  calc c * a = c * (b * b) * a := by rw [hb2, mul_one]
  _ = (c * b) * (b * a) := by group
  _ = (b * c)⁻¹ * (a * b)⁻¹ := by rw [abc2_ba_eq hb2 hc2, abc2_ba_eq ha2 hb2]
  _ = (a * b)⁻¹ * (b * c)⁻¹ := (hxy.inv_left.inv_right).symm.eq

/-- Theorem 9: Under `a^2 = b^2 = c^2 = (abc)^2 = 1`, `w₁ = ababcbcacabcbcbc = 1`. -/
theorem abc2_w1_eq_one {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (habc2 : a * b * c * (a * b * c) = 1) :
    a * b * a * b * c * b * c * a * c * a * b * c * b * c * b * c = 1 := by
  have hxy := abc2_even_generators_commute ha2 hb2 hc2 habc2
  have hcb := abc2_ba_eq hb2 hc2
  have hca := abc2_ca_eq ha2 hb2 hc2 hxy
  have h1 : a * b * a * b * c * b * c * a * c * a * b * c * b * c * b * c =
      (([0, 0, 3, 1, 3, 1, 3, 2, 2, 2] : List (Fin 4)).map (gen4 (a * b) (b * c))).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
    rw [show a * b * a * b * c * b * c * a * c * a * b * c * b * c * b * c =
        (a * b) * (a * b) * (c * b) * (c * a) * (c * a) * (b * c) * (b * c) * (b * c) by group,
        hcb, hca]
    group
  rw [h1, commute_list_prod hxy]; norm_num

lemma abc2_conj_a_zpow {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (habc2 : a * b * c * (a * b * c) = 1) (dx dy : ℤ) :
    a * ((a * b) ^ dx * (b * c) ^ dy) * a = (a * b) ^ (-dx) * (b * c) ^ (-dy) := by
  have hx : a * (a * b) * a = (a * b)⁻¹ := by
    calc a * (a * b) * a = (a * a) * (b * a) := by group
    _ = b * a := by rw [ha2, one_mul]
    _ = (a * b)⁻¹ := abc2_ba_eq ha2 hb2
  have hy : a * (b * c) * a = (b * c)⁻¹ := by
    have habc_eq : a * b * c = c * b * a := by
      have hinv : (a * b * c)⁻¹ = a * b * c := (eq_inv_of_mul_eq_one_left habc2).symm
      rw [← hinv, mul_inv_rev, mul_inv_rev,
          ← eq_inv_of_mul_eq_one_left ha2, ← eq_inv_of_mul_eq_one_left hb2,
          ← eq_inv_of_mul_eq_one_left hc2, mul_assoc]
    calc a * (b * c) * a = (a * b * c) * a := by group
    _ = (c * b * a) * a := by rw [habc_eq]
    _ = c * b * (a * a) := by group
    _ = c * b := by rw [ha2, mul_one]
    _ = (b * c)⁻¹ := abc2_ba_eq hb2 hc2
  have hconj_zpow : ∀ (u : G) (k : ℤ), a * u * a = u⁻¹ → a * u ^ k * a = u ^ (-k) := by
    intro u k hu
    have hmul : ∀ n : ℕ, a * u ^ n * a = (u⁻¹) ^ n := by
      intro n; induction n with
      | zero => simp [ha2]
      | succ m ih =>
        calc a * u ^ (m + 1) * a = (a * u ^ m * a) * (a * u * a) := by
              rw [pow_succ]
              calc a * (u ^ m * u) * a = a * u ^ m * (a * a) * u * a := by rw [ha2, mul_one]; group
              _ = (a * u ^ m * a) * (a * u * a) := by group
        _ = (u⁻¹) ^ (m + 1) := by rw [ih, hu, pow_succ]
    cases k with
    | ofNat n => simpa [zpow_neg, inv_zpow] using hmul n
    | negSucc n =>
      have h1 : a * u ^ (Int.negSucc n) * a = (a * u ^ (n + 1) * a)⁻¹ := by
        simp only [zpow_negSucc]
        have ha_inv : a⁻¹ = a := (eq_inv_of_mul_eq_one_left ha2).symm
        calc a * (u ^ (n + 1))⁻¹ * a = a⁻¹ * (u ^ (n + 1))⁻¹ * a⁻¹ := by rw [ha_inv]
        _ = (a * u ^ (n + 1) * a)⁻¹ := by group
      rw [h1, hmul (n + 1), ← inv_pow, inv_inv, Int.negSucc_eq, neg_neg]
      norm_cast
  calc a * ((a * b) ^ dx * (b * c) ^ dy) * a
      = (a * (a * b) ^ dx * a) * (a * (b * c) ^ dy * a) := by
        calc a * ((a * b) ^ dx * (b * c) ^ dy) * a
            = a * (a * b) ^ dx * (a * a) * (b * c) ^ dy * a := by rw [ha2, mul_one]; group
        _ = (a * (a * b) ^ dx * a) * (a * (b * c) ^ dy * a) := by group
  _ = (a * b) ^ (-dx) * (b * c) ^ (-dy) := by
        rw [hconj_zpow (a * b) dx hx, hconj_zpow (b * c) dy hy]

lemma abc2_odd_eq_one_forces_abab {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (habc2 : a * b * c * (a * b * c) = 1) (dx dy : ℤ)
    (ha_in : a = (a * b) ^ dx * (b * c) ^ dy) :
    a * b * a * b = 1 := by
  have hxy := abc2_even_generators_commute ha2 hb2 hc2 habc2
  have hcomm_ax : Commute a (a * b) := by
    have h : Commute ((a * b) ^ dx * (b * c) ^ dy) (a * b) :=
      ((Commute.refl (a * b)).zpow_left dx).mul_left (hxy.symm.zpow_left dy)
    rwa [← ha_in] at h
  have hba : a * b = b * a := by
    have hb_eq : b = a * b * a := by
      calc b = (a * a) * b := by rw [ha2, one_mul]
      _ = a * (a * b) := by rw [mul_assoc]
      _ = (a * b) * a := hcomm_ax.eq
    calc a * b = a * (a * b * a) := by conv_lhs => rw [hb_eq]
    _ = (a * a) * (b * a) := by group
    _ = b * a := by rw [ha2, one_mul]
  calc a * b * a * b = (a * b) * (b * a) := by rw [mul_assoc, ← hba, mul_assoc]
  _ = a * (b * b) * a := by group
  _ = 1 := by rw [hb2, mul_one, ha2]

lemma abc2_letter_coset {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) {s : G} (hs : s = a ∨ s = b ∨ s = c) :
    ∃ dx dy : ℤ, s = a * ((a * b) ^ dx * (b * c) ^ dy) := by
  rcases hs with h | h | h
  · rw [h]; exact ⟨0, 0, by simp⟩
  · rw [h]; exact ⟨1, 0, by simp [← mul_assoc, ha2]⟩
  · rw [h]; exact ⟨1, 1, by
      simp only [zpow_one]
      calc c = (a * a) * (b * b) * c := by rw [ha2, hb2, one_mul, one_mul]
      _ = a * ((a * b) * (b * c)) := by group⟩

lemma abc2_odd_list_in_coset {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (habc2 : a * b * c * (a * b * c) = 1) :
    ∀ (L : List G), (∀ s ∈ L, s = a ∨ s = b ∨ s = c) →
      (L.length % 2 = 0 → ∃ dx dy : ℤ, L.prod = (a * b) ^ dx * (b * c) ^ dy) ∧
      (L.length % 2 = 1 → ∃ dx dy : ℤ, L.prod = a * ((a * b) ^ dx * (b * c) ^ dy)) := by
  have hxy := abc2_even_generators_commute ha2 hb2 hc2 habc2
  intro L; induction L with
  | nil => intro _; exact ⟨fun _ => ⟨0, 0, by simp⟩, fun h => by simp at h⟩
  | cons s ts ih =>
    intro hmem
    obtain ⟨dx0, dy0, hs_eq⟩ := abc2_letter_coset ha2 hb2 (hmem s (List.mem_cons_self ..))
    have hts := ih (fun x hx => hmem x (List.mem_cons_of_mem s hx))
    constructor
    · intro heven
      obtain ⟨dx1, dy1, hts_eq⟩ := hts.2 (by simp only [List.length_cons] at heven; omega)
      refine ⟨-dx0 + dx1, -dy0 + dy1, ?_⟩
      rw [List.prod_cons, hs_eq, hts_eq]
      calc a * ((a * b) ^ dx0 * (b * c) ^ dy0) * (a * ((a * b) ^ dx1 * (b * c) ^ dy1))
          = (a * ((a * b) ^ dx0 * (b * c) ^ dy0) * a) * ((a * b) ^ dx1 * (b * c) ^ dy1) := by group
      _ = ((a * b) ^ (-dx0) * (b * c) ^ (-dy0)) * ((a * b) ^ dx1 * (b * c) ^ dy1) := by
          rw [abc2_conj_a_zpow ha2 hb2 hc2 habc2]
      _ = (a * b) ^ (-dx0 + dx1) * (b * c) ^ (-dy0 + dy1) := commute_zpow_mul hxy _ _ _ _
    · intro hodd
      obtain ⟨dx1, dy1, hts_eq⟩ := hts.1 (by simp only [List.length_cons] at hodd; omega)
      refine ⟨dx0 + dx1, dy0 + dy1, ?_⟩
      rw [List.prod_cons, hs_eq, hts_eq, mul_assoc, commute_zpow_mul hxy]

/-- Compact `d=6` witness table for `w₁ = ababcbcacabcbcbc` under `(abc)^2 = 1`. -/
lemma abc2_d6_witnesses {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (habc2 : a * b * c * (a * b * c) = 1) :
    (a * b * a * b * c * b = a * b * c * b * c * b * a * c) ∧
    (b * a * b * c * b * c = a * c * b * a * b * a * b * c) ∧
    (a * b * c * b * c * a = c * b * c * b) ∧
    (b * c * b * c * a * c = a * c * a * c * b * a * b * c) ∧
    (c * b * c * a * c * a = b * a * c * b * c * b * c * a) ∧
    (b * c * a * c * a * b = a * c * a * c) ∧
    (c * a * c * a * b * c = b * a * c * a) ∧
    (a * c * a * b * c * b = a * b * a * b) ∧
    (c * a * b * c * b * c = b * a * b * c) ∧
    (a * b * c * b * c * b = a * b * a * b * c * a * c * b) ∧
    (b * c * b * c * b * c = a * c * b * a * b * c * b * c) ∧
    (c * b * c * b * c * a = a * b * c * a * c * a * c * b) ∧
    (b * c * b * c * a * b = a * c * b * c) ∧
    (c * b * c * a * b * a = c * a * c * a) ∧
    (b * c * a * b * a * b = a * b * a * c) ∧
    (c * a * b * a * b * c = b * a * b * a) := by
  have hxy := abc2_even_generators_commute ha2 hb2 hc2 habc2
  have hba := abc2_ba_eq ha2 hb2
  have hcb := abc2_ba_eq hb2 hc2
  have hac := abc2_ac_eq (a := a) (c := c) hb2
  have hca := abc2_ca_eq ha2 hb2 hc2 hxy
  have hlist_eq : ∀ (u v : G) (L1 L2 : List (Fin 4)),
      u = (L1.map (gen4 (a * b) (b * c))).prod →
      v = (L2.map (gen4 (a * b) (b * c))).prod →
      (L1.count 0 : ℤ) - (L1.count 1 : ℤ) = (L2.count 0 : ℤ) - (L2.count 1 : ℤ) →
      (L1.count 2 : ℤ) - (L1.count 3 : ℤ) = (L2.count 2 : ℤ) - (L2.count 3 : ℤ) →
      u = v := by
    intro u v L1 L2 hu hv hx hy
    rw [hu, hv, commute_list_prod hxy L1, commute_list_prod hxy L2, hx, hy]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hlist_eq _ _ [0, 0, 3] [0, 3, 3, 0, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * a * b * c * b = (a * b) * (a * b) * (c * b) by group, hcb]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * c * b * c * b * a * c = (a * b) * (c * b) * (c * b) * (a * c) by group, hcb, hac]; group
    · decide
    · decide
  · apply hlist_eq _ _ [1, 2, 2] [0, 2, 1, 1, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * a * b * c * b * c = (b * a) * (b * c) * (b * c) by group, hba]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * c * b * a * b * a * b * c = (a * c) * (b * a) * (b * a) * (b * c) by group, hac, hba]; group
    · decide
    · decide
  · apply hlist_eq _ _ [0, 3, 1, 3] [3, 3]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * c * b * c * a = (a * b) * (c * b) * (c * a) by group, hcb, hca]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * b * c * b = (c * b) * (c * b) by group, hcb]
    · decide
    · decide
  · apply hlist_eq _ _ [2, 2, 0, 2] [0, 2, 0, 2, 1, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * c * b * c * a * c = (b * c) * (b * c) * (a * c) by group, hac]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * c * a * c * b * a * b * c = (a * c) * (a * c) * (b * a) * (b * c) by group, hac, hba]; group
    · decide
    · decide
  · apply hlist_eq _ _ [3, 1, 3, 1, 3] [1, 3, 3, 1, 3]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * b * c * a * c * a = (c * b) * (c * a) * (c * a) by group, hcb, hca]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * a * c * b * c * b * c * a = (b * a) * (c * b) * (c * b) * (c * a) by group, hba, hcb, hca]; group
    · decide
    · decide
  · apply hlist_eq _ _ [2, 0, 2, 0] [0, 2, 0, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * c * a * c * a * b = (b * c) * (a * c) * (a * b) by group, hac]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * c * a * c = (a * c) * (a * c) by group, hac]; group
    · decide
    · decide
  · apply hlist_eq _ _ [1, 3, 1, 3, 2] [1, 1, 3]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * a * c * a * b * c = (c * a) * (c * a) * (b * c) by group, hca]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * a * c * a = (b * a) * (c * a) by group, hba, hca]
    · decide
    · decide
  · apply hlist_eq _ _ [0, 2, 0, 3] [0, 0]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * c * a * b * c * b = (a * c) * (a * b) * (c * b) by group, hac, hcb]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * a * b = (a * b) * (a * b) by group]
    · decide
    · decide
  · apply hlist_eq _ _ [1, 3, 2, 2] [1, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * a * b * c * b * c = (c * a) * (b * c) * (b * c) by group, hca]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * a * b * c = (b * a) * (b * c) by group, hba]
    · decide
    · decide
  · apply hlist_eq _ _ [0, 3, 3] [0, 0, 1, 3, 3]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * c * b * c * b = (a * b) * (c * b) * (c * b) by group, hcb]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * a * b * c * a * c * b = (a * b) * (a * b) * (c * a) * (c * b) by group, hca, hcb]; group
    · decide
    · decide
  · apply hlist_eq _ _ [2, 2, 2] [0, 2, 1, 2, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * c * b * c * b * c = (b * c) * (b * c) * (b * c) by group]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * c * b * a * b * c * b * c = (a * c) * (b * a) * (b * c) * (b * c) by group, hac, hba]; group
    · decide
    · decide
  · apply hlist_eq _ _ [3, 3, 1, 3] [0, 1, 3, 1, 3, 3]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * b * c * b * c * a = (c * b) * (c * b) * (c * a) by group, hcb, hca]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * c * a * c * a * c * b = (a * b) * (c * a) * (c * a) * (c * b) by group, hca, hcb]; group
    · decide
    · decide
  · apply hlist_eq _ _ [2, 2, 0] [0, 2, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * c * b * c * a * b = (b * c) * (b * c) * (a * b) by group]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * c * b * c = (a * c) * (b * c) by group, hac]; group
    · decide
    · decide
  · apply hlist_eq _ _ [3, 1, 3, 1] [1, 3, 1, 3]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * b * c * a * b * a = (c * b) * (c * a) * (b * a) by group, hcb, hca, hba]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * a * c * a = (c * a) * (c * a) by group, hca]; group
    · decide
    · decide
  · apply hlist_eq _ _ [2, 0, 0] [0, 0, 2]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * c * a * b * a * b = (b * c) * (a * b) * (a * b) by group]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show a * b * a * c = (a * b) * (a * c) by group, hac]
    · decide
    · decide
  · apply hlist_eq _ _ [1, 3, 1, 2] [1, 1]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show c * a * b * a * b * c = (c * a) * (b * a) * (b * c) by group, hca, hba]; group
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, gen4]
      rw [show b * a * b * a = (b * a) * (b * a) by group, hba]
    · decide
    · decide

/-- Theorem 10 (MASTER NON-METABELIAN `(abc)^2 = 1` CAYLEY CLOSURE):
In ANY group `G` (finite or infinite, NOT metabelian) with 3 distinct non-identity involutions
`a, b, c` satisfying `(a * b * c)^2 = 1`, `cayleyGraph G {a, b, c}` has a simple `C₄`, `C₈`, or `C₁₆`. -/
theorem non_metabelian_abc2_cayley_has_pow2_cycle {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habc2 : a * b * c * (a * b * c) = 1) :
    HasPow2Cycle (cayleyGraph G {a, b, c}) := by
  by_cases h4 : HasSimpleCycleLen (cayleyGraph G {a, b, c}) 4
  · exact hasPow2_of_c4 h4
  by_cases h8 : HasSimpleCycleLen (cayleyGraph G {a, b, c}) 8
  · exact hasPow2_of_c8 h8
  apply hasPow2_of_c16
  let w : Fin 16 → G := ![a, b, a, b, c, b, c, a, c, a, b, c, b, c, b, c]
  have hw_mem : ∀ i : Fin 16, w i = a ∨ w i = b ∨ w i = c := fun i => by fin_cases i <;> simp [w]
  have hw_nb : ∀ i : Fin 16, w i ≠ w ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ := fun i => by
    fin_cases i <;> simp [w, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  have hinv : ∀ x : G, (x = a ∨ x = b ∨ x = c) → x * x = 1 := by rintro x (h | h | h) <;> rw [h] <;> assumption
  have hne1 : ∀ x : G, (x = a ∨ x = b ∨ x = c) → x ≠ 1 := by rintro x (h | h | h) <;> rw [h] <;> assumption
  have hmul_ne1 : ∀ x y : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → x ≠ y → x * y ≠ 1 := by
    intro x y hx hy hxy hmul; apply hxy
    calc x = x * (y * y) := by rw [hinv y hy, mul_one]
    _ = (x * y) * y := by rw [mul_assoc]
    _ = y := by rw [hmul, one_mul]
  have hodd_ne1 : ∀ L : List G, (∀ s ∈ L, s = a ∨ s = b ∨ s = c) → L.length % 2 = 1 → L.prod ≠ 1 := by
    intro L hL hodd hprod1
    obtain ⟨dx, dy, hcoset⟩ := (abc2_odd_list_in_coset ha2 hb2 hc2 habc2 L hL).2 hodd
    have ha_in : a = (a * b) ^ dx * (b * c) ^ dy := by
      calc a = a * L.prod := by rw [hprod1, mul_one]
      _ = (a * a) * ((a * b) ^ dx * (b * c) ^ dy) := by rw [hcoset, mul_assoc]
      _ = (a * b) ^ dx * (b * c) ^ dy := by rw [ha2, one_mul]
    exact h4 (cayley_word4_isCycle (by simp) (by simp) (by simp) (by simp) ha1 hb1 ha1 hb1
      (hmul_ne1 a b (by simp) (by simp) hab) (hmul_ne1 b a (by simp) (by simp) hab.symm)
      (abc2_odd_eq_one_forces_abab ha2 hb2 hc2 habc2 dx dy ha_in))
  have hlen4_ne1 : ∀ s₀ s₁ s₂ s₃ : G,
      (s₀ = a ∨ s₀ = b ∨ s₀ = c) → (s₁ = a ∨ s₁ = b ∨ s₁ = c) →
      (s₂ = a ∨ s₂ = b ∨ s₂ = c) → (s₃ = a ∨ s₃ = b ∨ s₃ = c) →
      s₀ ≠ s₁ → s₁ ≠ s₂ → s₀ * s₁ * s₂ * s₃ ≠ 1 := by
    intro s₀ s₁ s₂ s₃ h0 h1 h2 h3 h01 h12 hprod4
    have hm : ∀ s : G, (s = a ∨ s = b ∨ s = c) → s ∈ ({a, b, c} : Set G) := by rintro s (h | h | h) <;> simp [h]
    exact h4 (cayley_word4_isCycle (hm _ h0) (hm _ h1) (hm _ h2) (hm _ h3)
      (hne1 _ h0) (hne1 _ h1) (hne1 _ h2) (hne1 _ h3)
      (hmul_ne1 _ _ h0 h1 h01) (hmul_ne1 _ _ h1 h2 h12) hprod4)
  have hlen8_ne1 : ∀ u : Fin 8 → G,
      (∀ i, u i = a ∨ u i = b ∨ u i = c) →
      (∀ i, u i ≠ u ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) →
      u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7 ≠ 1 := by
    intro u hum hunb huprod
    rcases three_involution_word8_has_c4_or_c8 ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc u hum hunb huprod with h4' | h8'
    · exact h4 h4'
    · exact h8 h8'
  let subw : ℕ → ℕ → G := fun i d =>
    (List.ofFn (fun j : Fin d => w ⟨(i + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod
  have hW := abc2_d6_witnesses ha2 hb2 hc2 habc2
  have hd6_ne1 : ∀ i : Fin 16, subw i.val 6 ≠ 1 := by
    intro i hsub
    have h4t := hlen4_ne1
    have h8e : ∀ (u : Fin 8 → G), (∀ k, u k = a ∨ u k = b ∨ u k = c) →
        (∀ k, u k ≠ u ⟨(k.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) →
        ∀ (p : G), p = u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7 → p = 1 → False :=
      fun u hu hnb p hp hp1 => hlen8_ne1 u hu hnb (hp ▸ hp1)
    fin_cases i
    · exact h8e ![a, b, c, b, c, b, a, c] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (a * b * c * b * c * b * a * c) rfl (by rw [← hW.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h8e ![a, c, b, a, b, a, b, c] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (a * c * b * a * b * a * b * c) rfl (by rw [← hW.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t c b c b (by simp) (by simp) (by simp) (by simp) hbc.symm hbc (by rw [← hW.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h8e ![a, c, a, c, b, a, b, c] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (a * c * a * c * b * a * b * c) rfl (by rw [← hW.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h8e ![b, a, c, b, c, b, c, a] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (b * a * c * b * c * b * c * a) rfl (by rw [← hW.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t a c a c (by simp) (by simp) (by simp) (by simp) hac hac.symm (by rw [← hW.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t b a c a (by simp) (by simp) (by simp) (by simp) hab.symm hac (by rw [← hW.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t a b a b (by simp) (by simp) (by simp) (by simp) hab hab.symm (by rw [← hW.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t b a b c (by simp) (by simp) (by simp) (by simp) hab.symm hab (by rw [← hW.2.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h8e ![a, b, a, b, c, a, c, b] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (a * b * a * b * c * a * c * b) rfl (by rw [← hW.2.2.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h8e ![a, c, b, a, b, c, b, c] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (a * c * b * a * b * c * b * c) rfl (by rw [← hW.2.2.2.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h8e ![a, b, c, a, c, a, c, b] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (a * b * c * a * c * a * c * b) rfl (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t a c b c (by simp) (by simp) (by simp) (by simp) hac hbc.symm (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t c a c a (by simp) (by simp) (by simp) (by simp) hac.symm hac (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t a b a c (by simp) (by simp) (by simp) (by simp) hab hab.symm (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
    · exact h4t b a b a (by simp) (by simp) (by simp) (by simp) hab.symm hab (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa [subw, w, List.ofFn_succ, mul_assoc] using hsub)
  refine cayley_word16_isCycle w (fun j => by rcases hw_mem j with h | h | h <;> simp [h])
    (abc2_w1_eq_one ha2 hb2 hc2 habc2) ?_
  intro i d hd1 hd8
  by_cases hodd : d % 2 = 1
  · exact hodd_ne1 _ (fun s hs => by simp only [List.mem_ofFn] at hs; obtain ⟨j, rfl⟩ := hs; exact hw_mem _) (by simp [hodd])
  · have hd_cases : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · have h2 : subw i.val 2 = w i * w ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ := by
        simp [subw, List.ofFn_succ, Nat.mod_eq_of_lt i.isLt]
      show subw i.val 2 ≠ 1; rw [h2]; exact hmul_ne1 _ _ (hw_mem i) (hw_mem _) (hw_nb i)
    · set i1 : Fin 16 := ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
      set i2 : Fin 16 := ⟨(i.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
      set i3 : Fin 16 := ⟨(i.val + 3) % 16, Nat.mod_lt _ (by omega)⟩
      have h12 : (⟨(i1.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i2 := by ext; dsimp [i1, i2]; omega
      have hnb12 := hw_nb i1; rw [h12] at hnb12
      show subw i.val 4 ≠ 1
      have h4eq : subw i.val 4 = w i * w i1 * w i2 * w i3 := by
        simp [subw, i1, i2, i3, List.ofFn_succ, mul_assoc, Nat.mod_eq_of_lt i.isLt]
      rw [h4eq]; exact hlen4_ne1 _ _ _ _ (hw_mem i) (hw_mem i1) (hw_mem i2) (hw_mem i3) (hw_nb i) hnb12
    · exact hd6_ne1 i
    · let u : Fin 8 → G := fun j => w ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
      show subw i.val 8 ≠ 1
      have h8eq : subw i.val 8 = u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7 := by
        simp [subw, u, List.ofFn_succ, mul_assoc]
      rw [h8eq]
      by_cases hwrap_eq : u 7 = u 0
      · intro hprod8
        have hsub6 : subw ((i.val + 1) % 16) 6 = 1 := by
          have heq6 : subw ((i.val + 1) % 16) 6 = u 1 * u 2 * u 3 * u 4 * u 5 * u 6 := by
            simp only [subw, u, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
              mul_one, Fin.val_zero, Fin.val_succ, mul_assoc]
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> (congr 1; ext; dsimp; omega)
          rw [heq6]; have hu02 : u 0 * u 0 = 1 := hinv _ (hw_mem _)
          calc u 1 * u 2 * u 3 * u 4 * u 5 * u 6
              = (u 0 * u 0) * (u 1 * u 2 * u 3 * u 4 * u 5 * u 6) * (u 0 * u 0) := by rw [hu02, one_mul, mul_one]
          _ = u 0 * (u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7) * u 0 := by rw [hwrap_eq]; group
          _ = 1 := by rw [hprod8, mul_one, hu02]
        exact hd6_ne1 ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ hsub6
      · apply hlen8_ne1 u (fun j => hw_mem _)
        intro j
        by_cases hj7 : j.val = 7
        · have hj_eq : j = 7 := Fin.ext hj7
          rw [hj_eq]; exact hwrap_eq
        · have := hw_nb ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
          convert this using 2; ext; dsimp; omega

set_option maxHeartbeats 800000 in
/-- Theorem 11 (MASTER NON-CAYLEY BIPARTITE TAIT-COLORED CUBIC CLOSURE):
ANY (finite or infinite, NOT Cayley, NOT vertex-transitive) bipartite graph `G : SimpleGraph V`
with 3 fixed-point-free edge-disjoint matching involutions `Ma, Mb, Mc : Equiv.Perm V`
satisfying `(Ma * Mb * Mc)^2 = 1` unconditionally contains a simple `C₄`, `C₈`, or `C₁₆`. -/
theorem tait_abc2_bipartite_cubic_has_pow2_cycle {V : Type*} {G : SimpleGraph V}
    (v₀ : V) (col : V → Bool) (hbip : ∀ u v : V, G.Adj u v → col u ≠ col v)
    (Ma Mb Mc : Equiv.Perm V)
    (ha2 : Ma * Ma = 1) (hb2 : Mb * Mb = 1) (hc2 : Mc * Mc = 1)
    (hadj_a : ∀ v, G.Adj v (Ma v)) (hadj_b : ∀ v, G.Adj v (Mb v)) (hadj_c : ∀ v, G.Adj v (Mc v))
    (hdisj_ab : ∀ v, Ma v ≠ Mb v) (hdisj_ac : ∀ v, Ma v ≠ Mc v) (hdisj_bc : ∀ v, Mb v ≠ Mc v)
    (habc2 : Ma * Mb * Mc * (Ma * Mb * Mc) = 1) :
    HasPow2Cycle G := by
  have hflip : ∀ (M : Equiv.Perm V), (M = Ma ∨ M = Mb ∨ M = Mc) → ∀ v, col (M v) ≠ col v := by
    rintro M (h | h | h) v
    · rw [h]; exact (hbip v (Ma v) (hadj_a v)).symm
    · rw [h]; exact (hbip v (Mb v) (hadj_b v)).symm
    · rw [h]; exact (hbip v (Mc v) (hadj_c v)).symm
  have hcol_list : ∀ (L : List (Equiv.Perm V)), (∀ M ∈ L, M = Ma ∨ M = Mb ∨ M = Mc) →
      ∀ v, col (L.prod v) = if L.length % 2 = 0 then col v else !(col v) := by
    intro L; induction L with
    | nil => intro _ v; simp
    | cons M ts ih =>
      intro hmem v
      have hM := hflip M (hmem M (List.mem_cons_self ..)) (ts.prod v)
      have hnot : col (M (ts.prod v)) = !(col (ts.prod v)) := Bool.eq_not_iff.mpr hM
      have hts := ih (fun x hx => hmem x (List.mem_cons_of_mem M hx)) v
      simp only [List.prod_cons, Equiv.Perm.mul_apply, List.length_cons]
      rw [hnot, hts]
      by_cases he : ts.length % 2 = 0
      · have hodd : (ts.length + 1) % 2 ≠ 0 := by omega
        simp [he, hodd]
      · have hev : (ts.length + 1) % 2 = 0 := by omega
        simp [he, hev]
  have hodd_nofix : ∀ (L : List (Equiv.Perm V)), (∀ M ∈ L, M = Ma ∨ M = Mb ∨ M = Mc) →
      L.length % 2 = 1 → ∀ v, L.prod v ≠ v := by
    intro L hL hodd v hfix
    have hc := hcol_list L hL v; rw [hfix] at hc
    have hne0 : L.length % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hc
    cases hv : col v <;> simp [hv] at hc
  have hstep_adj : ∀ (M : Equiv.Perm V), (M = Ma ∨ M = Mb ∨ M = Mc) → ∀ v, G.Adj v (M v) := by
    rintro M (h | h | h) v
    · rw [h]; exact hadj_a v
    · rw [h]; exact hadj_b v
    · rw [h]; exact hadj_c v
  have hdisj2 : ∀ (M1 M2 : Equiv.Perm V), (M1 = Ma ∨ M1 = Mb ∨ M1 = Mc) →
      (M2 = Ma ∨ M2 = Mb ∨ M2 = Mc) → M1 ≠ M2 → ∀ v, (M2 * M1) v ≠ v := by
    intro M1 M2 h1 h2 hne v hfix
    have hM2_inv : M2 * M2 = 1 := by rcases h2 with h | h | h <;> rw [h] <;> assumption
    have hM1v : M1 v = M2 v := by
      have h := congrArg M2 hfix
      simp only [← Equiv.Perm.mul_apply, ← mul_assoc, hM2_inv, one_mul] at h; exact h
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      simp only [h1, h2] at hne hM1v
    all_goals first
      | exact absurd rfl hne
      | exact hdisj_ab v hM1v | exact hdisj_ab v hM1v.symm
      | exact hdisj_ac v hM1v | exact hdisj_ac v hM1v.symm
      | exact hdisj_bc v hM1v | exact hdisj_bc v hM1v.symm
  have hperm_cycle : ∀ {m : ℕ} (hm : 4 ≤ m) (u : Fin m → Equiv.Perm V) (v : V),
      (∀ i, u i = Ma ∨ u i = Mb ∨ u i = Mc) →
      (List.ofFn (fun j : Fin m => u ⟨m - 1 - j.val, by omega⟩)).prod v = v →
      (∀ (i : Fin m) (d : ℕ) (z : V), 1 ≤ d → d ≤ m / 2 →
        (List.ofFn (fun j : Fin d => u ⟨(i.val + d - 1 - j.val) % m, Nat.mod_lt _ (by omega)⟩)).prod z ≠ z) →
      HasSimpleCycleLen G m := by
    intro m hm u v hum hfix hnofix
    let subP : ℕ → ℕ → Equiv.Perm V := fun i d =>
      (List.ofFn (fun j : Fin d => u ⟨(i + d - 1 - j.val) % m, Nat.mod_lt _ (by omega)⟩)).prod
    let q : Fin m → V := fun k => subP 0 k.val v
    have hsplit : ∀ (i j : Fin m), i.val < j.val → q j = subP i.val (j.val - i.val) (q i) := by
      intro i j hij; simp only [q, subP, ← Equiv.Perm.mul_apply, ← List.prod_append]; congr 2
      apply List.ext_getElem
      · simp; omega
      · intro n h1 h2
        simp at h1 h2
        by_cases hn : n < j.val - i.val
        · rw [List.getElem_append_left (by simp; omega)]; simp only [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
    have hfix_m : subP 0 m v = v := by
      have hlist : (List.ofFn (fun j : Fin m => u ⟨(0 + m - 1 - j.val) % m, Nat.mod_lt _ (by omega)⟩)) =
          List.ofFn (fun j : Fin m => u ⟨m - 1 - j.val, by omega⟩) := by
        apply List.ext_getElem; · simp
        · intro n h1 h2
          simp at h1 h2
          simp only [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
      dsimp only [subP]; rw [hlist]; exact hfix
    have hcomp_fix : ∀ (i j : Fin m), i.val < j.val → q i = q j → subP j.val (m - (j.val - i.val)) (q j) = q j := by
      intro i j hij heq
      have h1 : subP 0 m = subP j.val (m - j.val) * subP i.val (j.val - i.val) * subP 0 i.val := by
        simp only [subP, ← List.prod_append]; congr 1
        apply List.ext_getElem
        · simp; omega
        · intro n h1' h2'
          simp at h1' h2'
          by_cases hmj : n < m - j.val
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases hmi : n < m - i.val
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
      have hwrap : subP j.val (m - (j.val - i.val)) = subP 0 i.val * subP j.val (m - j.val) := by
        simp only [subP, ← List.prod_append]; congr 1
        apply List.ext_getElem
        · simp; omega
        · intro n h1' h2'
          simp at h1' h2'
          by_cases hni : n < i.val
          · rw [List.getElem_append_left (by simp; omega)]; simp only [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
          · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
      have hfix_j : subP j.val (m - j.val) (q j) = v := by
        have hv := hfix_m; rw [h1] at hv
        simp only [Equiv.Perm.mul_apply] at hv
        have hqj : subP i.val (j.val - i.val) (subP 0 i.val v) = q j := (hsplit i j hij).symm
        rw [hqj] at hv; exact hv
      rw [hwrap, Equiv.Perm.mul_apply, hfix_j]; exact heq
    have hinj : Function.Injective q := by
      intro i j hij; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · by_cases hle : j.val - i.val ≤ m / 2
        · exact hnofix i (j.val - i.val) (q i) (by omega) hle (by rw [← hsplit i j hlt, hij])
        · exact hnofix j (m - (j.val - i.val)) (q j) (by omega) (by omega) (hcomp_fix i j hlt hij)
      · by_cases hle : i.val - j.val ≤ m / 2
        · exact hnofix j (i.val - j.val) (q j) (by omega) hle (by rw [← hsplit j i hgt, ← hij])
        · exact hnofix i (m - (i.val - j.val)) (q i) (by omega) (by omega) (hcomp_fix j i hgt hij.symm)
    have hadj : ∀ i : Fin m, G.Adj (q i) (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      by_cases him : i.val < m - 1
      · have hnext : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, by omega⟩ := by
          ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
        rw [hnext]
        have hstep : q ⟨i.val + 1, by omega⟩ = u i (q i) := by
          rw [hsplit i ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
          have h1 : subP i.val (i.val + 1 - i.val) = u i := by simp [subP, Nat.mod_eq_of_lt i.isLt]
          rw [h1]
        rw [hstep]; exact hstep_adj (u i) (hum i) (q i)
      · have hm0 : m - 1 < m := by omega
        have hi_eq : i = ⟨m - 1, hm0⟩ := by ext; dsimp; omega
        rw [hi_eq]
        have hwrap : (⟨((⟨m - 1, hm0⟩ : Fin m).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
          ext; dsimp; have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        rw [hwrap]
        have hq0 : q ⟨0, by omega⟩ = v := by simp [q, subP]
        have hstep : u ⟨m - 1, hm0⟩ (q ⟨m - 1, hm0⟩) = v := by
          have h1 : subP 0 m = u ⟨m - 1, hm0⟩ * subP 0 (m - 1) := by
            cases m with
            | zero => omega
            | succ m' =>
              simp only [subP, List.ofFn_succ, List.prod_cons, Nat.add_sub_cancel]
              congr 1
              · congr 1; exact Fin.ext (by dsimp; omega)
              · congr 1; apply List.ext_getElem; · simp
                · intro n h1' h2'
                  simp at h1' h2'
                  simp only [List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
          have hv := hfix_m; rw [h1, Equiv.Perm.mul_apply] at hv; exact hv
        rw [hq0, ← hstep]; exact hstep_adj (u ⟨m - 1, hm0⟩) (hum ⟨m - 1, hm0⟩) (q ⟨m - 1, hm0⟩)
    exact fin_cycle_to_hasSimpleCycleLen (by omega) q hinj hadj
  have hfix4_c4 : ∀ (M0 M1 M2 M3 : Equiv.Perm V) (v : V),
      (M0 = Ma ∨ M0 = Mb ∨ M0 = Mc) → (M1 = Ma ∨ M1 = Mb ∨ M1 = Mc) →
      (M2 = Ma ∨ M2 = Mb ∨ M2 = Mc) → (M3 = Ma ∨ M3 = Mb ∨ M3 = Mc) →
      M0 ≠ M1 → M1 ≠ M2 → M2 ≠ M3 → M3 ≠ M0 → (M3 * M2 * M1 * M0) v = v → HasSimpleCycleLen G 4 := by
    intro M0 M1 M2 M3 v h0 h1 h2 h3 h01 h12 h23 h30 hfix
    refine hperm_cycle le_rfl ![M0, M1, M2, M3] v (fun i => by fin_cases i <;> assumption)
      (by simpa [List.ofFn_succ, mul_assoc] using hfix) ?_
    intro i d z hd1 hd2
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · exact hodd_nofix _ (fun M hM => by simp only [List.mem_ofFn] at hM; obtain ⟨j, rfl⟩ := hM; fin_cases i <;> simp [h0, h1, h2, h3]) rfl z
    · fin_cases i
      · simpa [List.ofFn_succ] using hdisj2 M0 M1 h0 h1 h01 z
      · simpa [List.ofFn_succ] using hdisj2 M1 M2 h1 h2 h12 z
      · simpa [List.ofFn_succ] using hdisj2 M2 M3 h2 h3 h23 z
      · simpa [List.ofFn_succ] using hdisj2 M3 M0 h3 h0 h30 z
  have hfix8_c48 : ∀ (u : Fin 8 → Equiv.Perm V) (v : V),
      (∀ i, u i = Ma ∨ u i = Mb ∨ u i = Mc) →
      (∀ i, u i ≠ u ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) →
      (u 7 * u 6 * u 5 * u 4 * u 3 * u 2 * u 1 * u 0) v = v →
      HasSimpleCycleLen G 4 ∨ HasSimpleCycleLen G 8 := by
    intro u v hum hunb hfix
    by_cases h4 : HasSimpleCycleLen G 4
    · exact Or.inl h4
    · right
      refine hperm_cycle (by omega) u v hum (by simpa [List.ofFn_succ, mul_assoc] using hfix) ?_
      intro i d z hd1 hd4
      by_cases hodd : d % 2 = 1
      · exact hodd_nofix _ (fun M hM => by simp only [List.mem_ofFn] at hM; obtain ⟨j, rfl⟩ := hM; exact hum _) (by simp [hodd]) z
      · have hd24 : d = 2 ∨ d = 4 := by omega
        rcases hd24 with rfl | rfl
        · have heq : (List.ofFn (fun j : Fin 2 => u ⟨(i.val + 2 - 1 - j.val) % 8, Nat.mod_lt _ (by omega)⟩)).prod =
              u ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ * u i := by
            simp [List.ofFn_succ, Nat.mod_eq_of_lt i.isLt]
          rw [heq]; exact hdisj2 (u i) _ (hum i) (hum _) (hunb i) z
        · set i1 : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
          set i2 : Fin 8 := ⟨(i.val + 2) % 8, Nat.mod_lt _ (by omega)⟩
          set i3 : Fin 8 := ⟨(i.val + 3) % 8, Nat.mod_lt _ (by omega)⟩
          have h12 : (⟨(i1.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i2 := by ext; dsimp [i1, i2]; omega
          have h23 : (⟨(i2.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i3 := by ext; dsimp [i2, i3]; omega
          have hnb12 := hunb i1; rw [h12] at hnb12
          have hnb23 := hunb i2; rw [h23] at hnb23
          have heq : (List.ofFn (fun j : Fin 4 => u ⟨(i.val + 4 - 1 - j.val) % 8, Nat.mod_lt _ (by omega)⟩)).prod =
              u i3 * u i2 * u i1 * u i := by
            simp [i1, i2, i3, List.ofFn_succ, mul_assoc, Nat.mod_eq_of_lt i.isLt]
          rw [heq]; intro hfix4
          by_cases h30 : u i3 = u i
          · have hu02 : u i * u i = 1 := by rcases hum i with h | h | h <;> rw [h] <;> assumption
            have h2fix : (u i2 * u i1) (u i z) = u i z := by
              have h := congrArg (u i) hfix4; rw [h30] at h
              simp only [← Equiv.Perm.mul_apply, ← mul_assoc, hu02, one_mul] at h
              simpa [mul_assoc] using h
            exact hdisj2 (u i1) (u i2) (hum i1) (hum i2) hnb12 (u i z) h2fix
          · exact h4 (hfix4_c4 (u i) (u i1) (u i2) (u i3) z (hum i) (hum i1) (hum i2) (hum i3) (hunb i) hnb12 hnb23 h30 hfix4)
  by_cases h4 : HasSimpleCycleLen G 4
  · exact hasPow2_of_c4 h4
  by_cases h8 : HasSimpleCycleLen G 8
  · exact hasPow2_of_c8 h8
  apply hasPow2_of_c16
  have hab : Ma ≠ Mb := fun h => hdisj_ab v₀ (by rw [h])
  have hac : Ma ≠ Mc := fun h => hdisj_ac v₀ (by rw [h])
  have hbc : Mb ≠ Mc := fun h => hdisj_bc v₀ (by rw [h])
  let s : Fin 16 → Equiv.Perm V := ![Ma, Mb, Ma, Mb, Mc, Mb, Mc, Ma, Mc, Ma, Mb, Mc, Mb, Mc, Mb, Mc]
  let w : Fin 16 → Equiv.Perm V := fun i => s ⟨15 - i.val, by omega⟩
  have hw_mem : ∀ i : Fin 16, w i = Ma ∨ w i = Mb ∨ w i = Mc := fun i => by fin_cases i <;> simp [w, s]
  have hw_nb : ∀ i : Fin 16, w i ≠ w ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ := fun i => by
    fin_cases i <;> simp [w, s, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  have hs_prod : (List.ofFn (fun j : Fin 16 => w ⟨16 - 1 - j.val, by omega⟩)).prod = 1 := by
    have hlist : List.ofFn (fun j : Fin 16 => w ⟨16 - 1 - j.val, by omega⟩) = List.ofFn s := by
      apply List.ext_getElem; · simp
      · intro n h1 h2
        simp only [List.length_ofFn] at h1 h2
        simp only [List.getElem_ofFn, w]; congr 1; ext; dsimp; omega
    rw [hlist]; simpa [s, List.ofFn_succ, mul_assoc] using abc2_w1_eq_one ha2 hb2 hc2 habc2
  have hW := abc2_d6_witnesses ha2 hb2 hc2 habc2
  have hsub_len6_nofix : ∀ (i : Fin 16) (z : V),
      (List.ofFn (fun j : Fin 6 => w ⟨(i.val + 6 - 1 - j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod z ≠ z := by
    intro i z hfix
    have h4t : ∀ M0 M1 M2 M3 : Equiv.Perm V,
        (M0 = Ma ∨ M0 = Mb ∨ M0 = Mc) → (M1 = Ma ∨ M1 = Mb ∨ M1 = Mc) →
        (M2 = Ma ∨ M2 = Mb ∨ M2 = Mc) → (M3 = Ma ∨ M3 = Mb ∨ M3 = Mc) →
        M0 ≠ M1 → M1 ≠ M2 → M2 ≠ M3 → M3 ≠ M0 → (M3 * M2 * M1 * M0) z = z → False :=
      fun M0 M1 M2 M3 h0 h1 h2 h3 h01 h12 h23 h30 hf => h4 (hfix4_c4 M0 M1 M2 M3 z h0 h1 h2 h3 h01 h12 h23 h30 hf)
    have h8t : ∀ u : Fin 8 → Equiv.Perm V, (∀ k, u k = Ma ∨ u k = Mb ∨ u k = Mc) →
        (∀ k, u k ≠ u ⟨(k.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) →
        ∀ (P : Equiv.Perm V), P = u 7 * u 6 * u 5 * u 4 * u 3 * u 2 * u 1 * u 0 → P z = z → False :=
      fun u hu hnb P hP hf => by
        rcases hfix8_c48 u z hu hnb (hP ▸ hf) with h4' | h8'; exact h4 h4'; exact h8 h8'
    fin_cases i
    · exact h8t ![Mc, Mb, Mc, Mb, Ma, Mb, Mc, Ma] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (Ma * Mc * Mb * Ma * Mb * Mc * Mb * Mc) rfl (by rw [← hW.2.2.2.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h8t ![Mb, Mc, Ma, Mc, Mb, Ma, Mb, Ma] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (Ma * Mb * Ma * Mb * Mc * Ma * Mc * Mb) rfl (by rw [← hW.2.2.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Mc Mb Ma Mb (by simp) (by simp) (by simp) (by simp) hbc.symm hab.symm hab hbc (by rw [← hW.2.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Mb Ma Mb Ma (by simp) (by simp) (by simp) (by simp) hab.symm hab hab.symm hab (by rw [← hW.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Ma Mc Ma Mb (by simp) (by simp) (by simp) (by simp) hac hac.symm hab hab.symm (by rw [← hW.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Mc Ma Mc Ma (by simp) (by simp) (by simp) (by simp) hac.symm hac hac.symm hac (by rw [← hW.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h8t ![Ma, Mc, Mb, Mc, Mb, Mc, Ma, Mb] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (Mb * Ma * Mc * Mb * Mc * Mb * Mc * Ma) rfl (by rw [← hW.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h8t ![Mc, Mb, Ma, Mb, Mc, Ma, Mc, Ma] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (Ma * Mc * Ma * Mc * Mb * Ma * Mb * Mc) rfl (by rw [← hW.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Mb Mc Mb Mc (by simp) (by simp) (by simp) (by simp) hbc hbc.symm hbc hbc.symm (by rw [← hW.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h8t ![Mc, Mb, Ma, Mb, Ma, Mb, Mc, Ma] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (Ma * Mc * Mb * Ma * Mb * Ma * Mb * Mc) rfl (by rw [← hW.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h8t ![Mc, Ma, Mb, Mc, Mb, Mc, Mb, Ma] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (Ma * Mb * Mc * Mb * Mc * Mb * Ma * Mc) rfl (by rw [← hW.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Ma Mb Ma Mb (by simp) (by simp) (by simp) (by simp) hab hab.symm hab hab.symm (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Mc Ma Mb Ma (by simp) (by simp) (by simp) (by simp) hac.symm hab hab.symm hac (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Ma Mc Ma Mc (by simp) (by simp) (by simp) (by simp) hac hac.symm hac hac.symm (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h4t Mc Mb Mc Ma (by simp) (by simp) (by simp) (by simp) hbc.symm hbc hac.symm hac (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
    · exact h8t ![Mb, Mc, Ma, Mc, Ma, Mc, Mb, Ma] (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) (Ma * Mb * Mc * Ma * Mc * Ma * Mc * Mb) rfl (by rw [← hW.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [w, s, List.ofFn_succ, mul_assoc] using hfix)
  refine hperm_cycle (by omega) w v₀ hw_mem (by rw [hs_prod]; rfl) ?_
  intro i d z hd1 hd8
  by_cases hodd : d % 2 = 1
  · exact hodd_nofix _ (fun M hM => by simp only [List.mem_ofFn] at hM; obtain ⟨j, rfl⟩ := hM; exact hw_mem _) (by simp [hodd]) z
  · have hd_cases : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · have h2 : (List.ofFn (fun j : Fin 2 => w ⟨(i.val + 2 - 1 - j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod =
          w ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ * w i := by simp [List.ofFn_succ, Nat.mod_eq_of_lt i.isLt]
      rw [h2]; exact hdisj2 (w i) _ (hw_mem i) (hw_mem _) (hw_nb i) z
    · set i1 : Fin 16 := ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
      set i2 : Fin 16 := ⟨(i.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
      set i3 : Fin 16 := ⟨(i.val + 3) % 16, Nat.mod_lt _ (by omega)⟩
      have h12 : (⟨(i1.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i2 := by ext; dsimp [i1, i2]; omega
      have h23 : (⟨(i2.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i3 := by ext; dsimp [i2, i3]; omega
      have hnb12 := hw_nb i1; rw [h12] at hnb12
      have hnb23 := hw_nb i2; rw [h23] at hnb23
      have h4eq : (List.ofFn (fun j : Fin 4 => w ⟨(i.val + 4 - 1 - j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod =
          w i3 * w i2 * w i1 * w i := by simp [i1, i2, i3, List.ofFn_succ, mul_assoc, Nat.mod_eq_of_lt i.isLt]
      rw [h4eq]; intro hfix4
      by_cases h30 : w i3 = w i
      · have hw02 : w i * w i = 1 := by rcases hw_mem i with h | h | h <;> rw [h] <;> assumption
        have h2fix : (w i2 * w i1) (w i z) = w i z := by
          have h := congrArg (w i) hfix4; rw [h30] at h
          simp only [← Equiv.Perm.mul_apply, ← mul_assoc, hw02, one_mul] at h; simpa [mul_assoc] using h
        exact hdisj2 (w i1) (w i2) (hw_mem i1) (hw_mem i2) hnb12 (w i z) h2fix
      · exact h4 (hfix4_c4 (w i) (w i1) (w i2) (w i3) z (hw_mem i) (hw_mem i1) (hw_mem i2) (hw_mem i3) (hw_nb i) hnb12 hnb23 h30 hfix4)
    · exact hsub_len6_nofix i z
    · let u : Fin 8 → Equiv.Perm V := fun j => w ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
      have h8eq : (List.ofFn (fun j : Fin 8 => w ⟨(i.val + 8 - 1 - j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod =
          u 7 * u 6 * u 5 * u 4 * u 3 * u 2 * u 1 * u 0 := by simp [u, List.ofFn_succ, mul_assoc]
      rw [h8eq]
      by_cases hwrap_eq : u 7 = u 0
      · intro hfix
        have hu02 : u 0 * u 0 = 1 := by
          rcases hw_mem ⟨(i.val + 0) % 16, Nat.mod_lt _ (by omega)⟩ with h | h | h <;>
            (change w ⟨(i.val + 0) % 16, _⟩ * w ⟨(i.val + 0) % 16, _⟩ = 1; rw [h]; assumption)
        have hfix6 : (List.ofFn (fun j : Fin 6 => w ⟨(((i.val + 1) % 16) + 6 - 1 - j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod (u 0 z) = u 0 z := by
          have heq6 : (List.ofFn (fun j : Fin 6 => w ⟨(((i.val + 1) % 16) + 6 - 1 - j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod =
              u 6 * u 5 * u 4 * u 3 * u 2 * u 1 := by
            simp only [u, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Fin.val_zero, Fin.val_succ, mul_assoc]
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> (congr 1; ext; dsimp; omega)
          rw [heq6]
          have h1 := congrArg (u 0) hfix; rw [hwrap_eq] at h1
          simp only [← Equiv.Perm.mul_apply, ← mul_assoc, hu02, one_mul] at h1; simpa [mul_assoc] using h1
        exact hsub_len6_nofix ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ (u 0 z) hfix6
      · intro hfix
        rcases hfix8_c48 u z (fun j => hw_mem _) (fun j => by
          by_cases hj7 : j.val = 7
          · have hj_eq : j = 7 := Fin.ext hj7
            rw [hj_eq]; exact hwrap_eq
          · have := hw_nb ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
            convert this using 2; ext; dsimp; omega) hfix with h4' | h8'
        · exact h4 h4'
        · exact h8 h8'

/-! ## Part C: Complete Unconditional Closure of ALL 3-Involution Metabelian Cubic Cayley Graphs -/

/-- Theorem 12: In ANY metabelian group `G`, `W(a,b,c) = (abab)(cabc)(baba)(cbac) = 1`. -/
theorem metabelian_W16_eq_one {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) :
    a * b * a * b * c * a * b * c * b * a * b * a * c * b * a * c = 1 := by
  have ha_ab : Group.Abelianization.of a * Group.Abelianization.of a = 1 := by rw [← map_mul, ha2, map_one]
  have hb_ab : Group.Abelianization.of b * Group.Abelianization.of b = 1 := by rw [← map_mul, hb2, map_one]
  have hc_ab : Group.Abelianization.of c * Group.Abelianization.of c = 1 := by rw [← map_mul, hc2, map_one]
  have hu : Group.Abelianization.of (a * b * a * b) = 1 := by
    simp only [map_mul]
    calc Group.Abelianization.of a * Group.Abelianization.of b * Group.Abelianization.of a * Group.Abelianization.of b
        = (Group.Abelianization.of a * Group.Abelianization.of a) * (Group.Abelianization.of b * Group.Abelianization.of b) := by ac_rfl
    _ = 1 := by rw [ha_ab, hb_ab, mul_one]
  have hh : Group.Abelianization.of (b * a * c * a * b * c) = 1 := by
    simp only [map_mul]
    calc Group.Abelianization.of b * Group.Abelianization.of a * Group.Abelianization.of c *
          Group.Abelianization.of a * Group.Abelianization.of b * Group.Abelianization.of c
        = (Group.Abelianization.of a * Group.Abelianization.of a) * (Group.Abelianization.of b * Group.Abelianization.of b) *
          (Group.Abelianization.of c * Group.Abelianization.of c) := by ac_rfl
    _ = 1 := by rw [ha_ab, hb_ab, hc_ab, mul_one, mul_one]
  have hcomm_uh := hmeta _ _ hu hh
  have hab_h : (a * b) * (b * a * c * a * b * c) = c * a * b * c := by
    calc (a * b) * (b * a * c * a * b * c) = a * (b * b) * a * c * a * b * c := by group
    _ = (a * a) * c * a * b * c := by rw [hb2, mul_one]
    _ = c * a * b * c := by rw [ha2, one_mul]
  have hcomm_uw : (a * b * a * b) * (c * a * b * c) = (c * a * b * c) * (a * b * a * b) := by
    rw [← hab_h]
    calc (a * b * a * b) * ((a * b) * (b * a * c * a * b * c))
        = (a * b) * ((a * b * a * b) * (b * a * c * a * b * c)) := by group
    _ = (a * b) * ((b * a * c * a * b * c) * (a * b * a * b)) := by rw [hcomm_uh]
    _ = ((a * b) * (b * a * c * a * b * c)) * (a * b * a * b) := by group
  calc a * b * a * b * c * a * b * c * b * a * b * a * c * b * a * c
      = ((a * b * a * b) * (c * a * b * c)) * (b * a * b * a) * (c * b * a * c) := by group
  _ = ((c * a * b * c) * (a * b * a * b)) * (b * a * b * a) * (c * b * a * c) := by rw [hcomm_uw]
  _ = (c * a * b * c) * (a * b * a * (b * b) * a * b * a) * (c * b * a * c) := by group
  _ = (c * a * b * c) * (a * b * (a * a) * b * a) * (c * b * a * c) := by rw [hb2, mul_one]; group
  _ = (c * a * b * c) * (a * (b * b) * a) * (c * b * a * c) := by rw [ha2, mul_one]; group
  _ = (c * a * b * c) * (a * a) * (c * b * a * c) := by rw [hb2, mul_one]
  _ = c * a * b * (c * c) * b * a * c := by rw [ha2, mul_one]; group
  _ = c * a * (b * b) * a * c := by rw [hc2, mul_one]; group
  _ = c * (a * a) * c := by rw [hb2, mul_one]; group
  _ = 1 := by rw [ha2, mul_one, hc2]

/-- Theorem 13: In ANY metabelian group, an involution `x ∈ [G, G]` forces `C₄ ∨ C₈`. -/
theorem metabelian_involution_in_commutator_forces_c4_or_c8 {G : Type*} [Group G]
    (hmeta : IsMetabelian G) {x y z : G}
    (hx2 : x * x = 1) (hy2 : y * y = 1) (hz2 : z * z = 1)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hz1 : z ≠ 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx_in : Group.Abelianization.of x = 1) :
    HasSimpleCycleLen (cayleyGraph G {x, y, z}) 4 ∨
    HasSimpleCycleLen (cayleyGraph G {x, y, z}) 8 := by
  have hyxy_in : Group.Abelianization.of (y * x * y) = 1 := by
    have hy_ab : Group.Abelianization.of y * Group.Abelianization.of y = 1 := by rw [← map_mul, hy2, map_one]
    simp only [map_mul, hx_in, mul_one, hy_ab]
  have hcomm := hmeta _ _ hx_in hyxy_in
  have hxy4 : x * y * x * y * x * y * x * y = 1 := by
    calc x * y * x * y * x * y * x * y = (x * (y * x * y)) * (x * (y * x * y)) := by group
    _ = (x * (y * x * y)) * ((y * x * y) * x) := by rw [hcomm]
    _ = x * y * x * (y * y) * x * y * x := by group
    _ = x * y * (x * x) * y * x := by rw [hy2, mul_one]; group
    _ = x * (y * y) * x := by rw [hx2, mul_one]; group
    _ = 1 := by rw [hy2, mul_one, hx2]
  exact three_involution_word8_has_c4_or_c8 hx2 hy2 hz2 hx1 hy1 hz1 hxy hxz hyz
    ![x, y, x, y, x, y, x, y] (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp [hxy, hxy.symm]) hxy4

/-- Theorem 14: Two commutation relations `c*(a*b)=(a*b)*c` and `a*(b*c)=(b*c)*a` force `C₄ ∨ C₈`. -/
theorem two_comm_relations_force_c4_or_c8 {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc_ab : c * (a * b) = (a * b) * c) (ha_bc : a * (b * c) = (b * c) * a) :
    HasSimpleCycleLen (cayleyGraph G {a, b, c}) 4 ∨
    HasSimpleCycleLen (cayleyGraph G {a, b, c}) 8 := by
  set z := a * b * c with hz_def
  have hza : z * a = a * z := by
    calc z * a = a * (b * c * a) := by rw [hz_def]; group
    _ = a * (a * (b * c)) := by rw [← ha_bc]
    _ = (a * a) * (b * c) := by group
    _ = b * c := by rw [ha2, one_mul]
    _ = (a * a) * b * c := by rw [ha2, one_mul]
    _ = a * z := by rw [hz_def]; group
  have hzc : z * c = c * z := by
    calc z * c = (a * b) * (c * c) := by rw [hz_def, mul_assoc]
    _ = a * b := by rw [hc2, mul_one]
    _ = (c * c) * (a * b) := by rw [hc2, one_mul]
    _ = c * (c * (a * b)) := by group
    _ = c * ((a * b) * c) := by rw [hc_ab]
    _ = c * z := by rw [hz_def]
  have hab_eq_zc : a * b = z * c := by
    calc a * b = a * b * (c * c) := by rw [hc2, mul_one]
    _ = z * c := by rw [hz_def]; group
  have hbc_eq_az : b * c = a * z := by
    calc b * c = (a * a) * (b * c) := by rw [ha2, one_mul]
    _ = a * z := by rw [hz_def]; group
  have hab2_eq_z2 : a * b * a * b = z * z := by
    calc a * b * a * b = (z * c) * (z * c) := by rw [mul_assoc, ← hab_eq_zc, ← mul_assoc, hab_eq_zc]
    _ = z * (c * z) * c := by group
    _ = z * (z * c) * c := by rw [← hzc]
    _ = z * z * (c * c) := by group
    _ = z * z := by rw [hc2, mul_one]
  have hbc2_eq_z2 : b * c * b * c = z * z := by
    calc b * c * b * c = (a * z) * (a * z) := by rw [mul_assoc, ← hbc_eq_az, ← mul_assoc, hbc_eq_az]
    _ = a * (z * a) * z := by group
    _ = a * (a * z) * z := by rw [hza]
    _ = (a * a) * (z * z) := by group
    _ = z * z := by rw [ha2, one_mul]
  have h8 : a * b * a * b * c * b * c * b = 1 := by
    calc a * b * a * b * c * b * c * b = (a * b * a * b) * (c * b * c * b) := by group
    _ = (b * c * b * c) * (c * b * c * b) := by rw [hab2_eq_z2, ← hbc2_eq_z2]
    _ = b * c * b * (c * c) * b * c * b := by group
    _ = b * c * (b * b) * c * b := by rw [hc2, mul_one]; group
    _ = b * (c * c) * b := by rw [hb2, mul_one]; group
    _ = 1 := by rw [hc2, mul_one, hb2]
  exact three_involution_word8_has_c4_or_c8 ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc
    ![a, b, a, b, c, b, c, b] (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp [hab, hab.symm, hbc, hbc.symm]) h8

def gen3 {G : Type*} (a b c : G) : Fin 3 → G
  | 0 => a
  | 1 => b
  | 2 => c

/-- Helper: Exact abelianization parity evaluation for any `List (Fin 3)` of involutions! -/
lemma ab_eval_fin3 {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) (L : List (Fin 3)) :
    Group.Abelianization.of (L.map (gen3 a b c)).prod =
      (if L.count 0 % 2 = 1 then Group.Abelianization.of a else 1) *
      (if L.count 1 % 2 = 1 then Group.Abelianization.of b else 1) *
      (if L.count 2 % 2 = 1 then Group.Abelianization.of c else 1) := by
  have ha_ab : Group.Abelianization.of a * Group.Abelianization.of a = 1 := by rw [← map_mul, ha2, map_one]
  have hb_ab : Group.Abelianization.of b * Group.Abelianization.of b = 1 := by rw [← map_mul, hb2, map_one]
  have hc_ab : Group.Abelianization.of c * Group.Abelianization.of c = 1 := by rw [← map_mul, hc2, map_one]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    fin_cases x
    · have hc0 : (⟨0, by omega⟩ :: xs).count 0 = xs.count 0 + 1 := by simp
      have hc1 : (⟨0, by omega⟩ :: xs).count 1 = xs.count 1 := by simp
      have hc2' : (⟨0, by omega⟩ :: xs).count 2 = xs.count 2 := by simp
      have hg : gen3 a b c ⟨0, by omega⟩ = a := rfl
      rw [hc0, hc1, hc2', hg]
      by_cases h0 : xs.count 0 % 2 = 1
      · have h0' : (xs.count 0 + 1) % 2 ≠ 1 := by omega
        simp only [h0, h0', ↓reduceIte, one_mul]
        calc Group.Abelianization.of a * (Group.Abelianization.of a *
              (if xs.count 1 % 2 = 1 then Group.Abelianization.of b else 1) *
              (if xs.count 2 % 2 = 1 then Group.Abelianization.of c else 1))
            = (Group.Abelianization.of a * Group.Abelianization.of a) *
              ((if xs.count 1 % 2 = 1 then Group.Abelianization.of b else 1) *
               (if xs.count 2 % 2 = 1 then Group.Abelianization.of c else 1)) := by ac_rfl
        _ = _ := by rw [ha_ab, one_mul]
      · have h0' : (xs.count 0 + 1) % 2 = 1 := by omega
        simp only [h0, h0', ↓reduceIte, one_mul]; ac_rfl
    · have hc0 : (⟨1, by omega⟩ :: xs).count 0 = xs.count 0 := by simp
      have hc1 : (⟨1, by omega⟩ :: xs).count 1 = xs.count 1 + 1 := by simp
      have hc2' : (⟨1, by omega⟩ :: xs).count 2 = xs.count 2 := by simp
      have hg : gen3 a b c ⟨1, by omega⟩ = b := rfl
      rw [hc0, hc1, hc2', hg]
      by_cases h1 : xs.count 1 % 2 = 1
      · have h1' : (xs.count 1 + 1) % 2 ≠ 1 := by omega
        simp only [h1, h1', ↓reduceIte, mul_one]
        calc Group.Abelianization.of b * ((if xs.count 0 % 2 = 1 then Group.Abelianization.of a else 1) *
              Group.Abelianization.of b * (if xs.count 2 % 2 = 1 then Group.Abelianization.of c else 1))
            = (Group.Abelianization.of b * Group.Abelianization.of b) *
              ((if xs.count 0 % 2 = 1 then Group.Abelianization.of a else 1) *
               (if xs.count 2 % 2 = 1 then Group.Abelianization.of c else 1)) := by ac_rfl
        _ = _ := by rw [hb_ab, one_mul]
      · have h1' : (xs.count 1 + 1) % 2 = 1 := by omega
        simp only [h1, h1', ↓reduceIte, mul_one]; ac_rfl
    · have hc0 : (⟨2, by omega⟩ :: xs).count 0 = xs.count 0 := by simp
      have hc1 : (⟨2, by omega⟩ :: xs).count 1 = xs.count 1 := by simp
      have hc2' : (⟨2, by omega⟩ :: xs).count 2 = xs.count 2 + 1 := by simp
      have hg : gen3 a b c ⟨2, by omega⟩ = c := rfl
      rw [hc0, hc1, hc2', hg]
      by_cases h2 : xs.count 2 % 2 = 1
      · have h2' : (xs.count 2 + 1) % 2 ≠ 1 := by omega
        simp only [h2, h2', ↓reduceIte, mul_one]
        calc Group.Abelianization.of c * ((if xs.count 0 % 2 = 1 then Group.Abelianization.of a else 1) *
              (if xs.count 1 % 2 = 1 then Group.Abelianization.of b else 1) * Group.Abelianization.of c)
            = (Group.Abelianization.of c * Group.Abelianization.of c) *
              ((if xs.count 0 % 2 = 1 then Group.Abelianization.of a else 1) *
               (if xs.count 1 % 2 = 1 then Group.Abelianization.of b else 1)) := by ac_rfl
        _ = _ := by rw [hc_ab, one_mul]
      · have h2' : (xs.count 2 + 1) % 2 = 1 := by omega
        simp only [h2, h2', ↓reduceIte, mul_one]; ac_rfl

set_option maxHeartbeats 800000 in
/-- Theorem 15 (Exact Self-Intersection Dichotomy for `W₁₆(a, b, c)`):
If `cayleyGraph G {a, b, c}` has no `C₄` and no `C₈`, then `W(a,b,c)` yields a simple `C₁₆`,
OR `(a * b * c)^2 = 1`, OR `c * (a * b) = (a * b) * c`. -/
theorem metabelian_W16_simple_or_comm_or_abc2 {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hno4 : ¬ HasSimpleCycleLen (cayleyGraph G {a, b, c}) 4)
    (hno8 : ¬ HasSimpleCycleLen (cayleyGraph G {a, b, c}) 8) :
    HasSimpleCycleLen (cayleyGraph G {a, b, c}) 16 ∨
    a * b * c * (a * b * c) = 1 ∨
    c * (a * b) = (a * b) * c := by
  by_cases habc2 : a * b * c * (a * b * c) = 1
  · exact Or.inr (Or.inl habc2)
  by_cases hcab : c * (a * b) = (a * b) * c
  · exact Or.inr (Or.inr hcab)
  left
  let idx : Fin 16 → Fin 3 := ![0, 1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 0, 2, 1, 0, 2]
  let w : Fin 16 → G := fun i => gen3 a b c (idx i)
  have hw_mem : ∀ i : Fin 16, w i = a ∨ w i = b ∨ w i = c := fun i => by fin_cases i <;> simp [w, idx, gen3]
  have hw_nb : ∀ i : Fin 16, w i ≠ w ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ := fun i => by
    fin_cases i <;> simp [w, idx, gen3, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  have hinv : ∀ x : G, (x = a ∨ x = b ∨ x = c) → x * x = 1 := by rintro x (h | h | h) <;> rw [h] <;> assumption
  have hne1 : ∀ x : G, (x = a ∨ x = b ∨ x = c) → x ≠ 1 := by rintro x (h | h | h) <;> rw [h] <;> assumption
  have hmul_ne1 : ∀ x y : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → x ≠ y → x * y ≠ 1 := by
    intro x y hx hy hxy hmul; apply hxy
    calc x = x * (y * y) := by rw [hinv y hy, mul_one]
    _ = (x * y) * y := by rw [mul_assoc]
    _ = y := by rw [hmul, one_mul]
  have ha_not_comm : Group.Abelianization.of a ≠ 1 := fun h => by
    rcases metabelian_involution_in_commutator_forces_c4_or_c8 hmeta ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc h with h4 | h8
    exact hno4 h4; exact hno8 h8
  have hb_not_comm : Group.Abelianization.of b ≠ 1 := fun h => by
    have hs : ({b, a, c} : Set G) = {a, b, c} := by ext x; simp; tauto
    rcases metabelian_involution_in_commutator_forces_c4_or_c8 hmeta hb2 ha2 hc2 hb1 ha1 hc1 hab.symm hbc hac h with h4 | h8
    rw [hs] at h4; exact hno4 h4; rw [hs] at h8; exact hno8 h8
  have hc_not_comm : Group.Abelianization.of c ≠ 1 := fun h => by
    have hs : ({c, a, b} : Set G) = {a, b, c} := by ext x; simp; tauto
    rcases metabelian_involution_in_commutator_forces_c4_or_c8 hmeta hc2 ha2 hb2 hc1 ha1 hb1 hac.symm hbc.symm hab h with h4 | h8
    rw [hs] at h4; exact hno4 h4; rw [hs] at h8; exact hno8 h8
  have hlen3_ne1 : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x * y * z ≠ 1 := by
    intro x y z hx hy hz hxy hyz hxyz
    by_cases hxz : x = z
    · subst hxz; exact hne1 y hy (by
        calc y = (x * x) * y * (x * x) := by rw [hinv x hx, one_mul, mul_one]
        _ = x * (x * y * x) * x := by group
        _ = 1 := by rw [hxyz, mul_one, hinv x hx])
    · rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        rcases hz with hz | hz | hz <;>
        (rw [hx, hy, hz] at hxy hyz hxz hxyz; try (exact hxy rfl); try (exact hyz rfl); try (exact hxz rfl))
      · exact three_involution_no_abc_eq_one ha2 hb2 hc2 ha1 hb1 hab hno4 hxyz
      · have hs : ({a, c, b} : Set G) = {a, b, c} := by ext u; simp; tauto
        exact three_involution_no_abc_eq_one ha2 hc2 hb2 ha1 hc1 hac (by rwa [hs]) hxyz
      · have hs : ({b, a, c} : Set G) = {a, b, c} := by ext u; simp; tauto
        exact three_involution_no_abc_eq_one hb2 ha2 hc2 hb1 ha1 hab.symm (by rwa [hs]) hxyz
      · have hs : ({b, c, a} : Set G) = {a, b, c} := by ext u; simp; tauto
        exact three_involution_no_abc_eq_one hb2 hc2 ha2 hb1 hc1 hbc (by rwa [hs]) hxyz
      · have hs : ({c, a, b} : Set G) = {a, b, c} := by ext u; simp; tauto
        exact three_involution_no_abc_eq_one hc2 ha2 hb2 hc1 ha1 hac.symm (by rwa [hs]) hxyz
      · have hs : ({c, b, a} : Set G) = {a, b, c} := by ext u; simp; tauto
        exact three_involution_no_abc_eq_one hc2 hb2 ha2 hc1 hb1 hbc.symm (by rwa [hs]) hxyz
  have hlen4_ne1 : ∀ s₀ s₁ s₂ s₃ : G,
      (s₀ = a ∨ s₀ = b ∨ s₀ = c) → (s₁ = a ∨ s₁ = b ∨ s₁ = c) →
      (s₂ = a ∨ s₂ = b ∨ s₂ = c) → (s₃ = a ∨ s₃ = b ∨ s₃ = c) →
      s₀ ≠ s₁ → s₁ ≠ s₂ → s₀ * s₁ * s₂ * s₃ ≠ 1 := by
    intro s₀ s₁ s₂ s₃ h0 h1 h2 h3 h01 h12 hprod4
    have hm : ∀ s : G, (s = a ∨ s = b ∨ s = c) → s ∈ ({a, b, c} : Set G) := by rintro s (h | h | h) <;> simp [h]
    exact hno4 (cayley_word4_isCycle (hm _ h0) (hm _ h1) (hm _ h2) (hm _ h3)
      (hne1 _ h0) (hne1 _ h1) (hne1 _ h2) (hne1 _ h3)
      (hmul_ne1 _ _ h0 h1 h01) (hmul_ne1 _ _ h1 h2 h12) hprod4)
  have hlen8_ne1 : ∀ u : Fin 8 → G,
      (∀ i, u i = a ∨ u i = b ∨ u i = c) →
      (∀ i, u i ≠ u ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) →
      u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7 ≠ 1 := by
    intro u hum hunb huprod
    rcases three_involution_word8_has_c4_or_c8 ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc u hum hunb huprod with h4 | h8
    exact hno4 h4; exact hno8 h8
  let subw : ℕ → ℕ → G := fun i d =>
    (List.ofFn (fun j : Fin d => w ⟨(i + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod
  have hsub_ab : ∀ i d : ℕ, subw i d = 1 →
      let L := List.ofFn (fun j : Fin d => idx ⟨(i + j.val) % 16, Nat.mod_lt _ (by omega)⟩)
      (if L.count 0 % 2 = 1 then Group.Abelianization.of a else 1) *
      (if L.count 1 % 2 = 1 then Group.Abelianization.of b else 1) *
      (if L.count 2 % 2 = 1 then Group.Abelianization.of c else 1) = 1 := by
    intro i d hsub
    have hmap : (List.ofFn (fun j : Fin d => idx ⟨(i + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).map (gen3 a b c) =
        List.ofFn (fun j : Fin d => w ⟨(i + j.val) % 16, Nat.mod_lt _ (by omega)⟩) := by
      simp [w, List.map_ofFn, Function.comp_def]
    have h1 := ab_eval_fin3 ha2 hb2 hc2 (List.ofFn (fun j : Fin d => idx ⟨(i + j.val) % 16, Nat.mod_lt _ (by omega)⟩))
    rw [hmap] at h1
    dsimp only; rw [← h1]; simpa [subw] using congrArg Group.Abelianization.of hsub
  have hd5_ne1 : ∀ i : Fin 16, subw i.val 5 ≠ 1 := by
    intro i hsub
    have hab5 := hsub_ab i.val 5 hsub
    fin_cases i
    all_goals first
      | (simp [idx, List.ofFn_succ, List.ofFn_zero] at hab5; exact ha_not_comm hab5)
      | (simp [idx, List.ofFn_succ, List.ofFn_zero] at hab5; exact hb_not_comm hab5)
      | (simp [idx, List.ofFn_succ, List.ofFn_zero] at hab5; exact hc_not_comm hab5)
      | (have h1 : b * c * b * a * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
         exact hlen3_ne1 c b a (by simp) (by simp) (by simp) hbc.symm hab.symm (by
           calc c * b * a = (b * b) * (c * b * a) * (b * b) := by rw [hb2, one_mul, mul_one]
           _ = b * (b * c * b * a * b) * b := by group
           _ = 1 := by rw [h1, mul_one, hb2]))
      | (have h1 : a * c * a * b * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
         exact hlen3_ne1 c a b (by simp) (by simp) (by simp) hac.symm hab (by
           calc c * a * b = (a * a) * (c * a * b) * (a * a) := by rw [ha2, one_mul, mul_one]
           _ = a * (a * c * a * b * a) * a := by group
           _ = 1 := by rw [h1, mul_one, ha2]))
  have hd6_ne1 : ∀ i : Fin 16, subw i.val 6 ≠ 1 := by
    intro i hsub
    fin_cases i
    · have h1 : a * b * a * b * c * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hlen4_ne1 b a b c (by simp) (by simp) (by simp) (by simp) hab.symm hab (by
        calc b * a * b * c = (a * a) * (b * a * b * c) * (a * a) := by rw [ha2, one_mul, mul_one]
        _ = a * (a * b * a * b * c * a) * a := by group
        _ = 1 := by rw [h1, mul_one, ha2])
    · have h1 : b * a * b * c * a * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hmul_ne1 b c (by simp) (by simp) hbc (by
        calc b * c = (a * a) * (b * c) * (a * a) := by rw [ha2, one_mul, mul_one]
        _ = a * (b * b) * a * b * c * a * (b * b) * a := by rw [hb2]; group
        _ = a * b * (b * a * b * c * a * b) * b * a := by group
        _ = a * (b * b) * a := by rw [h1, mul_one]; group
        _ = 1 := by rw [hb2, mul_one, ha2])
    · have h1 : a * b * c * a * b * c = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact habc2 (by simpa [mul_assoc] using h1)
    · have h1 : b * c * a * b * c * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hmul_ne1 a b (by simp) (by simp) hab (by
        calc a * b = (c * c) * (a * b) * (c * c) := by rw [hc2, one_mul, mul_one]
        _ = c * (b * b) * c * a * b * c * (b * b) * c := by rw [hb2]; group
        _ = c * b * (b * c * a * b * c * b) * b * c := by group
        _ = c * (b * b) * c := by rw [h1, mul_one]; group
        _ = 1 := by rw [hb2, mul_one, hc2])
    · have h1 : c * a * b * c * b * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      apply hcab
      calc c * (a * b) = c * a * b * (c * c) := by rw [hc2, mul_one, mul_assoc]
      _ = c * a * b * c * (b * (a * a) * b) * c := by rw [ha2, mul_one, hb2, mul_one, mul_assoc]
      _ = (c * a * b * c * b * a) * (a * b * c) := by group
      _ = (a * b) * c := by rw [h1, one_mul, mul_assoc]
    · have h1 : a * b * c * b * a * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      have hc_eq : c = b * a * b * a * b := by
        calc c = (b * (a * a) * b) * c * (b * (a * (b * b) * a) * b) := by
              simp only [ha2, hb2, mul_one, one_mul]
        _ = (b * a) * (a * b * c * b * a * b) * (b * a * b) := by group
        _ = b * a * b * a * b := by rw [h1, mul_one]; group
      exact habc2 (by
        rw [hc_eq]
        calc a * b * (b * a * b * a * b) * (a * b * (b * a * b * a * b))
            = a * (b * b) * a * b * a * b * a * (b * b) * a * b * a * b := by group
        _ = (a * a) * b * a * b * (a * a) * b * a * b := by rw [hb2, mul_one]; group
        _ = b * a * (b * b) * a * b := by rw [ha2, one_mul, mul_one]; group
        _ = b * (a * a) * b := by rw [hb2, mul_one]; group
        _ = 1 := by rw [ha2, mul_one, hb2])
    · have h1 : b * c * b * a * b * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      have hc_eq : c = b * a * b * a * b := by
        calc c = (b * b) * c * (b * (a * (b * (a * a) * b) * a) * b) := by
              rw [ha2, mul_one, hb2, mul_one, ha2, mul_one, hb2, one_mul, mul_one]
        _ = b * (b * c * b * a * b * a) * (a * b * a * b) := by group
        _ = b * a * b * a * b := by rw [h1, mul_one]; group
      exact habc2 (by
        rw [hc_eq]
        calc a * b * (b * a * b * a * b) * (a * b * (b * a * b * a * b))
            = a * (b * b) * a * b * a * b * a * (b * b) * a * b * a * b := by group
        _ = (a * a) * b * a * b * (a * a) * b * a * b := by rw [hb2, mul_one]; group
        _ = b * a * (b * b) * a * b := by rw [ha2, one_mul, mul_one]; group
        _ = b * (a * a) * b := by rw [hb2, mul_one]; group
        _ = 1 := by rw [ha2, mul_one, hb2])
    · have h1 : c * b * a * b * a * c = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hlen4_ne1 b a b a (by simp) (by simp) (by simp) (by simp) hab.symm hab (by
        calc b * a * b * a = (c * c) * (b * a * b * a) * (c * c) := by rw [hc2, one_mul, mul_one]
        _ = c * (c * b * a * b * a * c) * c := by group
        _ = 1 := by rw [h1, mul_one, hc2])
    · have h1 : b * a * b * a * c * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hlen4_ne1 a b a c (by simp) (by simp) (by simp) (by simp) hab hab.symm (by
        calc a * b * a * c = (b * b) * (a * b * a * c) * (b * b) := by rw [hb2, one_mul, mul_one]
        _ = b * (b * a * b * a * c * b) * b := by group
        _ = 1 := by rw [h1, mul_one, hb2])
    · have h1 : a * b * a * c * b * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hmul_ne1 a c (by simp) (by simp) hac (by
        calc a * c = (b * b) * (a * c) * (b * b) := by rw [hb2, one_mul, mul_one]
        _ = b * (a * a) * b * a * c * b * (a * a) * b := by rw [ha2]; group
        _ = b * a * (a * b * a * c * b * a) * a * b := by group
        _ = b * (a * a) * b := by rw [h1, mul_one]; group
        _ = 1 := by rw [ha2, mul_one, hb2])
    · have h1 : b * a * c * b * a * c = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      apply habc2
      have hca : c * a * b * c * a * b = 1 := by
        calc c * a * b * c * a * b = c⁻¹ * a⁻¹ * b⁻¹ * c⁻¹ * a⁻¹ * b⁻¹ := by
              rw [← eq_inv_of_mul_eq_one_left ha2, ← eq_inv_of_mul_eq_one_left hb2, ← eq_inv_of_mul_eq_one_left hc2]
        _ = (b * a * c * b * a * c)⁻¹ := by group
        _ = 1 := by rw [h1, inv_one]
      calc a * b * c * (a * b * c) = (c * c) * (a * b * c * a * b * c) := by rw [hc2, one_mul]; group
      _ = c * (c * a * b * c * a * b) * c := by group
      _ = 1 := by rw [hca, mul_one, hc2]
    · have h1 : a * c * b * a * c * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hmul_ne1 b a (by simp) (by simp) hab.symm (by
        calc b * a = (c * c) * (b * a) * (c * c) := by rw [hc2, one_mul, mul_one]
        _ = c * (a * a) * c * b * a * c * (a * a) * c := by rw [ha2]; group
        _ = c * a * (a * c * b * a * c * a) * a * c := by group
        _ = c * (a * a) * c := by rw [h1, mul_one]; group
        _ = 1 := by rw [ha2, mul_one, hc2])
    · have h1 : c * b * a * c * a * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      apply hcab
      have hba : (a * b) * (b * a) = 1 := by calc (a * b) * (b * a) = a * (b * b) * a := by group
        _ = 1 := by rw [hb2, mul_one, ha2]
      calc c * (a * b) = (a * b) * (c * c) * (b * a) * c * (a * b) := by rw [hc2, mul_one, hba, one_mul]
      _ = (a * b) * c * (c * b * a * c * a * b) := by group
      _ = (a * b) * c := by rw [h1, mul_one]
    · have h1 : b * a * c * a * b * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      have hc_eq : c = a * b * a * b * a := by
        calc c = (a * (b * b) * a) * c * (a * (b * (a * a) * b) * a) := by
              simp only [ha2, hb2, mul_one, one_mul]
        _ = (a * b) * (b * a * c * a * b * a) * (a * b * a) := by group
        _ = a * b * a * b * a := by rw [h1, mul_one]; group
      exact habc2 (by
        rw [hc_eq]
        calc a * b * (a * b * a * b * a) * (a * b * (a * b * a * b * a))
            = a * b * a * b * a * b * (a * a) * b * a * b * a * b * a := by group
        _ = a * b * a * b * a * (b * b) * a * b * a * b * a := by rw [ha2, mul_one]; group
        _ = a * b * a * b * (a * a) * b * a * b * a := by rw [hb2, mul_one]; group
        _ = a * b * a * (b * b) * a * b * a := by rw [ha2, mul_one]; group
        _ = a * b * (a * a) * b * a := by rw [hb2, mul_one]; group
        _ = a * (b * b) * a := by rw [ha2, mul_one]; group
        _ = 1 := by rw [hb2, mul_one, ha2])
    · have h1 : a * c * a * b * a * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      have hc_eq : c = a * b * a * b * a := by
        calc c = (a * a) * c * (a * (b * (a * (b * b) * a) * b) * a) := by
              rw [hb2, mul_one, ha2, mul_one, hb2, mul_one, ha2, one_mul, mul_one]
        _ = a * (a * c * a * b * a * b) * (b * a * b * a) := by group
        _ = a * b * a * b * a := by rw [h1, mul_one]; group
      exact habc2 (by
        rw [hc_eq]
        calc a * b * (a * b * a * b * a) * (a * b * (a * b * a * b * a))
            = a * b * a * b * a * b * (a * a) * b * a * b * a * b * a := by group
        _ = a * b * a * b * a * (b * b) * a * b * a * b * a := by rw [ha2, mul_one]; group
        _ = a * b * a * b * (a * a) * b * a * b * a := by rw [hb2, mul_one]; group
        _ = a * b * a * (b * b) * a * b * a := by rw [ha2, mul_one]; group
        _ = a * b * (a * a) * b * a := by rw [hb2, mul_one]; group
        _ = a * (b * b) * a := by rw [ha2, mul_one]; group
        _ = 1 := by rw [hb2, mul_one, ha2])
    · have h1 : c * a * b * a * b * c = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
      exact hlen4_ne1 a b a b (by simp) (by simp) (by simp) (by simp) hab hab.symm (by
        calc a * b * a * b = (c * c) * (a * b * a * b) * (c * c) := by rw [hc2, one_mul, mul_one]
        _ = c * (c * a * b * a * b * c) * c := by group
        _ = 1 := by rw [h1, mul_one, hc2])
  have hd7_ne1 : ∀ i : Fin 16, subw i.val 7 ≠ 1 := by
    intro i hsub
    have hab7 := hsub_ab i.val 7 hsub
    fin_cases i
    all_goals first
      | (simp [idx, List.ofFn_succ, List.ofFn_zero] at hab7; exact ha_not_comm hab7)
      | (simp [idx, List.ofFn_succ, List.ofFn_zero] at hab7; exact hb_not_comm hab7)
      | (simp [idx, List.ofFn_succ, List.ofFn_zero] at hab7; exact hc_not_comm hab7)
      | (have h1 : a * b * a * b * c * a * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
         have hc_eq : c = b * a * b * a * b * a := by
           calc c = (b * (a * (b * (a * a) * b) * a) * b) * c * (a * (b * b) * a) := by
                 rw [ha2, hb2, mul_one, mul_one, ha2, mul_one, hb2, mul_one, ha2, mul_one, hb2, one_mul]
           _ = (b * a * b * a) * (a * b * a * b * c * a * b) * (b * a) := by group
           _ = b * a * b * a * b * a := by rw [h1, mul_one]; group
         have hc_inv : c = a * b * a * b * a * b := by
           calc c = c⁻¹ := eq_inv_of_mul_eq_one_left hc2
           _ = (b * a * b * a * b * a)⁻¹ := by rw [← hc_eq]
           _ = a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ := by group
           _ = a * b * a * b * a * b := by rw [← eq_inv_of_mul_eq_one_left ha2, ← eq_inv_of_mul_eq_one_left hb2]
         exact hlen4_ne1 a c a c (by simp) (by simp) (by simp) (by simp) hac hac.symm (by
           calc a * c * a * c = a * (b * a * b * a * b * a) * a * c := by conv_lhs => lhs; lhs; rhs; rw [hc_eq]
           _ = (a * b * a * b * a * b) * (a * a) * c := by group
           _ = 1 := by rw [ha2, mul_one, ← hc_inv, hc2]))
      | (have h1 : a * b * c * b * a * b * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
         exact hlen3_ne1 c b a (by simp) (by simp) (by simp) hbc.symm hab.symm (by
           calc c * b * a = (b * (a * a) * b) * (c * b * a) * (b * (a * a) * b) := by rw [ha2, mul_one, hb2, one_mul, mul_one]
           _ = (b * a) * (a * b * c * b * a * b * a) * (a * b) := by group
           _ = b * (a * a) * b := by rw [h1, mul_one]; group
           _ = 1 := by rw [ha2, mul_one, hb2]))
      | (have h1 : b * a * b * a * c * b * a = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
         have hc_eq : c = a * b * a * b * a * b := by
           calc c = (a * (b * (a * (b * b) * a) * b) * a) * c * (b * (a * a) * b) := by
                 rw [ha2, hb2, mul_one, mul_one, hb2, mul_one, ha2, mul_one, hb2, mul_one, ha2, one_mul]
           _ = (a * b * a * b) * (b * a * b * a * c * b * a) * (a * b) := by group
           _ = a * b * a * b * a * b := by rw [h1, mul_one]; group
         have hc_inv : c = b * a * b * a * b * a := by
           calc c = c⁻¹ := eq_inv_of_mul_eq_one_left hc2
           _ = (a * b * a * b * a * b)⁻¹ := by rw [← hc_eq]
           _ = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ := by group
           _ = b * a * b * a * b * a := by rw [← eq_inv_of_mul_eq_one_left ha2, ← eq_inv_of_mul_eq_one_left hb2]
         exact hlen4_ne1 a c a c (by simp) (by simp) (by simp) (by simp) hac hac.symm (by
           calc a * c * a * c = a * (b * a * b * a * b * a) * a * c := by conv_lhs => lhs; lhs; rhs; rw [hc_inv]
           _ = (a * b * a * b * a * b) * (a * a) * c := by group
           _ = 1 := by rw [ha2, mul_one, ← hc_eq, hc2]))
      | (have h1 : b * a * c * a * b * a * b = 1 := by simpa [subw, w, idx, gen3, List.ofFn_succ, mul_assoc] using hsub
         exact hlen3_ne1 c a b (by simp) (by simp) (by simp) hac.symm hab (by
           calc c * a * b = (a * (b * b) * a) * (c * a * b) * (a * (b * b) * a) := by rw [hb2, mul_one, ha2, one_mul, mul_one]
           _ = (a * b) * (b * a * c * a * b * a * b) * (b * a) := by group
           _ = a * (b * b) * a := by rw [h1, mul_one]; group
           _ = 1 := by rw [hb2, mul_one, ha2]))
  refine cayley_word16_isCycle w (fun j => by rcases hw_mem j with h | h | h <;> simp [h])
    (metabelian_W16_eq_one hmeta ha2 hb2 hc2) ?_
  intro i d hd1 hd8
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]; exact hne1 _ (hw_mem i)
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    exact hmul_ne1 _ _ (hw_mem i) (hw_mem _) (hw_nb i)
  · set i1 : Fin 16 := ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
    set i2 : Fin 16 := ⟨(i.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
    have h12 : (⟨(i1.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i2 := by ext; dsimp [i1, i2]; omega
    have hnb12 := hw_nb i1; rw [h12] at hnb12
    show subw i.val 3 ≠ 1
    have h3eq : subw i.val 3 = w i * w i1 * w i2 := by simp [subw, i1, i2, List.ofFn_succ, mul_assoc, Nat.mod_eq_of_lt i.isLt]
    rw [h3eq]; exact hlen3_ne1 _ _ _ (hw_mem i) (hw_mem i1) (hw_mem i2) (hw_nb i) hnb12
  · set i1 : Fin 16 := ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
    set i2 : Fin 16 := ⟨(i.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
    set i3 : Fin 16 := ⟨(i.val + 3) % 16, Nat.mod_lt _ (by omega)⟩
    have h12 : (⟨(i1.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i2 := by ext; dsimp [i1, i2]; omega
    have hnb12 := hw_nb i1; rw [h12] at hnb12
    show subw i.val 4 ≠ 1
    have h4eq : subw i.val 4 = w i * w i1 * w i2 * w i3 := by simp [subw, i1, i2, i3, List.ofFn_succ, mul_assoc, Nat.mod_eq_of_lt i.isLt]
    rw [h4eq]; exact hlen4_ne1 _ _ _ _ (hw_mem i) (hw_mem i1) (hw_mem i2) (hw_mem i3) (hw_nb i) hnb12
  · exact hd5_ne1 i
  · exact hd6_ne1 i
  · exact hd7_ne1 i
  · let u : Fin 8 → G := fun j => w ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
    show subw i.val 8 ≠ 1
    have h8eq : subw i.val 8 = u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7 := by simp [subw, u, List.ofFn_succ, mul_assoc]
    rw [h8eq]
    by_cases hwrap_eq : u 7 = u 0
    · intro hprod8
      have hsub6 : subw ((i.val + 1) % 16) 6 = 1 := by
        have heq6 : subw ((i.val + 1) % 16) 6 = u 1 * u 2 * u 3 * u 4 * u 5 * u 6 := by
          simp only [subw, u, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
            mul_one, Fin.val_zero, Fin.val_succ, mul_assoc]
          congr 1 <;> try (congr 1; ext; dsimp; omega)
          congr 1 <;> try (congr 1; ext; dsimp; omega)
          congr 1 <;> try (congr 1; ext; dsimp; omega)
          congr 1 <;> try (congr 1; ext; dsimp; omega)
          congr 1 <;> (congr 1; ext; dsimp; omega)
        rw [heq6]; have hu02 : u 0 * u 0 = 1 := hinv _ (hw_mem _)
        calc u 1 * u 2 * u 3 * u 4 * u 5 * u 6
            = (u 0 * u 0) * (u 1 * u 2 * u 3 * u 4 * u 5 * u 6) * (u 0 * u 0) := by rw [hu02, one_mul, mul_one]
        _ = u 0 * (u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7) * u 0 := by rw [hwrap_eq]; group
        _ = 1 := by rw [hprod8, mul_one, hu02]
      exact hd6_ne1 ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ hsub6
    · apply hlen8_ne1 u (fun j => hw_mem _)
      intro j
      by_cases hj7 : j.val = 7
      · have hj_eq : j = 7 := Fin.ext hj7
        rw [hj_eq]; exact hwrap_eq
      · have := hw_nb ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
        convert this using 2; ext; dsimp; omega

/-- Theorem 16 (MASTER UNCONDITIONAL 3-INVOLUTION METABELIAN CLOSURE):
For EVERY (finite or infinite) metabelian group `G` and EVERY 3 distinct non-identity
involutions `a, b, c : G`, `cayleyGraph G {a, b, c}` unconditionally contains a simple `C₄`, `C₈`, or `C₁₆`. -/
theorem metabelian_three_involution_cayley_has_pow2_cycle {G : Type*} [Group G]
    (hmeta : IsMetabelian G) {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasPow2Cycle (cayleyGraph G {a, b, c}) := by
  by_cases h4 : HasSimpleCycleLen (cayleyGraph G {a, b, c}) 4
  · exact hasPow2_of_c4 h4
  by_cases h8 : HasSimpleCycleLen (cayleyGraph G {a, b, c}) 8
  · exact hasPow2_of_c8 h8
  rcases metabelian_W16_simple_or_comm_or_abc2 hmeta ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc h4 h8 with
    h16 | habc2 | hc_ab
  · exact hasPow2_of_c16 h16
  · exact non_metabelian_abc2_cayley_has_pow2_cycle ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc habc2
  · have hs : ({b, c, a} : Set G) = {a, b, c} := by ext x; simp; tauto
    rcases metabelian_W16_simple_or_comm_or_abc2 hmeta hb2 hc2 ha2 hb1 hc1 ha1 hbc hab.symm hac.symm
        (by rwa [hs]) (by rwa [hs]) with h16' | hbca2 | ha_bc
    · rw [hs] at h16'; exact hasPow2_of_c16 h16'
    · have habc2 : a * b * c * (a * b * c) = 1 := by
        calc a * b * c * (a * b * c) = a * (b * c * a * (b * c * a)) * a := by
              calc a * b * c * (a * b * c) = a * b * c * a * b * c * (a * a) := by rw [ha2, mul_one]; group
              _ = a * (b * c * a * (b * c * a)) * a := by group
        _ = 1 := by rw [hbca2, mul_one, ha2]
      exact non_metabelian_abc2_cayley_has_pow2_cycle ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc habc2
    · rcases two_comm_relations_force_c4_or_c8 ha2 hb2 hc2 ha1 hb1 hc1 hab hac hbc hc_ab ha_bc with h4' | h8'
      · exact hasPow2_of_c4 h4'
      · exact hasPow2_of_c8 h8'

/-! ## Part D: Degree-≥ 4 Metabelian Cayley Graph Closure for Girth ≥ 7 -/

/-- Theorem 17: In ANY metabelian group `G`, `[[a, b], [b⁻¹, a⁻¹]] = abABBAbabaBAABab = 1`. -/
theorem metabelian_deg4_W16_eq_one {G : Type*} [Group G] (hmeta : IsMetabelian G) (a b : G) :
    a * b * a⁻¹ * b⁻¹ * b⁻¹ * a⁻¹ * b * a * b * a * b⁻¹ * a⁻¹ * a⁻¹ * b⁻¹ * a * b = 1 := by
  have hu : Group.Abelianization.of (a * b * a⁻¹ * b⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    calc Group.Abelianization.of a * Group.Abelianization.of b * (Group.Abelianization.of a)⁻¹ * (Group.Abelianization.of b)⁻¹
        = (Group.Abelianization.of a * (Group.Abelianization.of a)⁻¹) * (Group.Abelianization.of b * (Group.Abelianization.of b)⁻¹) := by ac_rfl
    _ = 1 := by simp
  have hv : Group.Abelianization.of (b⁻¹ * a⁻¹ * b * a) = 1 := by
    simp only [map_mul, map_inv]
    calc (Group.Abelianization.of b)⁻¹ * (Group.Abelianization.of a)⁻¹ * Group.Abelianization.of b * Group.Abelianization.of a
        = ((Group.Abelianization.of a)⁻¹ * Group.Abelianization.of a) * ((Group.Abelianization.of b)⁻¹ * Group.Abelianization.of b) := by ac_rfl
    _ = 1 := by simp
  have hcomm := hmeta _ _ hu hv
  calc a * b * a⁻¹ * b⁻¹ * b⁻¹ * a⁻¹ * b * a * b * a * b⁻¹ * a⁻¹ * a⁻¹ * b⁻¹ * a * b
      = ((a * b * a⁻¹ * b⁻¹) * (b⁻¹ * a⁻¹ * b * a)) * (b * a * b⁻¹ * a⁻¹) * (a⁻¹ * b⁻¹ * a * b) := by group
  _ = ((b⁻¹ * a⁻¹ * b * a) * (a * b * a⁻¹ * b⁻¹)) * (b * a * b⁻¹ * a⁻¹) * (a⁻¹ * b⁻¹ * a * b) := by rw [hcomm]
  _ = 1 := by group

/-- Theorem 18: In ANY metabelian group `G`, if `b ∈ [G, G]`, then `[b, a * b * a⁻¹] = 1` (length 8). -/
theorem metabelian_deg4_gen_in_commutator_word8 {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b : G} (hb_in : Group.Abelianization.of b = 1) :
    b * a * b * a⁻¹ * b⁻¹ * a * b⁻¹ * a⁻¹ = 1 := by
  have haba_in : Group.Abelianization.of (a * b * a⁻¹) = 1 := by simp [map_mul, map_inv, hb_in]
  have hcomm := hmeta _ _ hb_in haba_in
  calc b * a * b * a⁻¹ * b⁻¹ * a * b⁻¹ * a⁻¹ = (b * (a * b * a⁻¹)) * (b⁻¹ * (a * b⁻¹ * a⁻¹)) := by group
  _ = ((a * b * a⁻¹) * b) * (b⁻¹ * (a * b⁻¹ * a⁻¹)) := by rw [hcomm]
  _ = 1 := by group

/-- No non-backtracking word relation of length `< k` in `S` (i.e. girth `≥ k`). -/
def NoShortWordRel {G : Type*} [Group G] (S : Set G) (k : ℕ) : Prop :=
  ∀ (L : List G), 1 ≤ L.length → L.length < k →
    (∀ s ∈ L, s ∈ S) →
    (∀ i : ℕ, (hi : i + 1 < L.length) → L[i] * L[i + 1] ≠ 1) →
    L.prod ≠ 1

/-- Helper: Exact abelianization evaluation for `List (Fin 4)` mapped to `gen4 a b`. -/
lemma ab_eval_fin4 {G : Type*} [Group G] (a b : G) (L : List (Fin 4)) :
    Group.Abelianization.of (L.map (gen4 a b)).prod =
      (Group.Abelianization.of a) ^ ((L.count 0 : ℤ) - (L.count 1 : ℤ)) *
      (Group.Abelianization.of b) ^ ((L.count 2 : ℤ) - (L.count 3 : ℤ)) := by
  have hmap : (L.map (gen4 a b)).map Group.Abelianization.of = L.map (gen4 (Group.Abelianization.of a) (Group.Abelianization.of b)) := by
    rw [List.map_map]; congr 1; funext u; fin_cases u <;> simp [gen4]
  rw [map_list_prod, hmap]
  exact commute_list_prod (Commute.all (Group.Abelianization.of a) (Group.Abelianization.of b)) L

set_option maxHeartbeats 800000 in
/-- Theorem 19 (MASTER DEGREE-≥ 4 METABELIAN GIRTH-≥ 7 CLOSURE):
For EVERY (finite or infinite) metabelian group `G` and EVERY two non-involution generators
`a, b : G` (`a^2 ≠ 1`, `b^2 ≠ 1`, `a ≠ b`, `a ≠ b⁻¹`) whose Cayley graph on `{a, a⁻¹, b, b⁻¹}`
has girth `≥ 7`, `cayleyGraph G {a, a⁻¹, b, b⁻¹}` unconditionally contains a simple `C₈` or `C₁₆`. -/
theorem metabelian_deg4_girth7_has_pow2_cycle {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b : G} (ha2 : a * a ≠ 1) (hb2 : b * b ≠ 1) (hab : a ≠ b) (hab_inv : a ≠ b⁻¹)
    (hg7 : NoShortWordRel ({a, a⁻¹, b, b⁻¹} : Set G) 7) :
    HasPow2Cycle (cayleyGraph G {a, a⁻¹, b, b⁻¹}) := by
  set S : Set G := {a, a⁻¹, b, b⁻¹}
  have ha_mul_b : a * b ≠ 1 := fun h => hab_inv (eq_inv_of_mul_eq_one_left h)
  have ha_mul_B : a * b⁻¹ ≠ 1 := fun h => hab (by simpa using eq_inv_of_mul_eq_one_left h)
  have hA_mul_b : a⁻¹ * b ≠ 1 := fun h => hab (by simpa using (eq_inv_of_mul_eq_one_right h).symm)
  have hA_mul_B : a⁻¹ * b⁻¹ ≠ 1 := fun h => hab_inv (by have := congrArg Inv.inv (eq_inv_of_mul_eq_one_left h); simpa using this)
  have hb_mul_a : b * a ≠ 1 := fun h => hab_inv (eq_inv_of_mul_eq_one_right h)
  have hb_mul_A : b * a⁻¹ ≠ 1 := fun h => hab (by simpa using (eq_inv_of_mul_eq_one_left h).symm)
  have hB_mul_a : b⁻¹ * a ≠ 1 := fun h => hab (by simpa using eq_inv_of_mul_eq_one_right h)
  have hB_mul_A : b⁻¹ * a⁻¹ ≠ 1 := fun h => hab_inv (by have := congrArg Inv.inv (eq_inv_of_mul_eq_one_right h); simpa using this)
  have hA2 : a⁻¹ * a⁻¹ ≠ 1 := fun h => ha2 (by have := congrArg Inv.inv h; simp [mul_inv_rev] at this; exact this)
  have hB2 : b⁻¹ * b⁻¹ ≠ 1 := fun h => hb2 (by have := congrArg Inv.inv h; simp [mul_inv_rev] at this; exact this)
  have hword8_c8 : ∀ (u : Fin 8 → G), (∀ i, u i ∈ S) →
      (∀ i, u i * u ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ ≠ 1) →
      u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7 = 1 →
      HasSimpleCycleLen (cayleyGraph G S) 8 := by
    intro u hum hunb huprod
    refine cayley_word8_isCycle u hum huprod ?_
    intro i d hd1 hd4
    apply hg7 _ (by simp; omega) (by simp; omega)
    · intro s hs; simp only [List.mem_ofFn] at hs; obtain ⟨j, rfl⟩ := hs; exact hum _
    · intro k hk; simp only [List.length_ofFn] at hk; simp only [List.getElem_ofFn]
      have := hunb ⟨(i.val + k) % 8, Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨(i.val + (k + 1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
          ⟨((i.val + k) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; omega
      rw [hidx]; exact this
  by_cases h8 : HasSimpleCycleLen (cayleyGraph G S) 8
  · exact hasPow2_of_c8 h8
  apply hasPow2_of_c16
  have ha_not_comm : Group.Abelianization.of a ≠ 1 := fun h =>
    h8 (hword8_c8 ![a, b, a, b⁻¹, a⁻¹, b, a⁻¹, b⁻¹] (fun i => by fin_cases i <;> simp [S])
      (fun i => by fin_cases i <;> simp [ha_mul_b, hb_mul_a, ha_mul_B, hB_mul_A, hA_mul_b, hb_mul_A, hA_mul_B, hB_mul_a])
      (metabelian_deg4_gen_in_commutator_word8 hmeta (a := b) (b := a) h))
  have hb_not_comm : Group.Abelianization.of b ≠ 1 := fun h =>
    h8 (hword8_c8 ![b, a, b, a⁻¹, b⁻¹, a, b⁻¹, a⁻¹] (fun i => by fin_cases i <;> simp [S])
      (fun i => by fin_cases i <;> simp [ha_mul_b, hb_mul_a, ha_mul_B, hB_mul_A, hA_mul_b, hb_mul_A, hA_mul_B, hB_mul_a])
      (metabelian_deg4_gen_in_commutator_word8 hmeta (a := a) (b := b) h))
  let idx : Fin 16 → Fin 4 := ![0, 2, 1, 3, 3, 1, 2, 0, 2, 0, 3, 1, 1, 3, 0, 2]
  let w : Fin 16 → G := fun i => gen4 a b (idx i)
  have hw_mem : ∀ i : Fin 16, w i ∈ S := fun i => by fin_cases i <;> simp [w, idx, gen4, S]
  have hw_nb : ∀ i : Fin 16, w i * w ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ ≠ 1 := fun i => by
    fin_cases i <;> simp [w, idx, gen4, hA2, hB2, ha_mul_b, hb_mul_a, ha_mul_B,
      hB_mul_A, hA_mul_b, hb_mul_A, hA_mul_B, hB_mul_a]
  refine cayley_word16_isCycle w hw_mem (metabelian_deg4_W16_eq_one hmeta a b) ?_
  intro i d hd1 hd8
  by_cases hlt7 : d < 7
  · apply hg7 _ (by simp; omega) (by simp; omega)
    · intro s hs; simp only [List.mem_ofFn] at hs; obtain ⟨j, rfl⟩ := hs; exact hw_mem _
    · intro k hk; simp only [List.length_ofFn] at hk; simp only [List.getElem_ofFn]
      have := hw_nb ⟨(i.val + k) % 16, Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨(i.val + (k + 1)) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) =
          ⟨((i.val + k) % 16 + 1) % 16, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; omega
      rw [hidx]; exact this
  · have hd78 : d = 7 ∨ d = 8 := by omega
    rcases hd78 with rfl | rfl
    · intro hsub
      have hmap : (List.ofFn (fun j : Fin 7 => idx ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).map (gen4 a b) =
          List.ofFn (fun j : Fin 7 => w ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩) := by
        simp [w]
      have hab7 := ab_eval_fin4 a b (List.ofFn (fun j : Fin 7 => idx ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩))
      rw [hmap, hsub, map_one] at hab7
      fin_cases i
      all_goals
        simp [idx, List.ofFn_succ, List.ofFn_zero] at hab7
        first
        | exact ha_not_comm hab7.symm
        | exact hb_not_comm hab7.symm
        | exact ha_not_comm (by simpa using congrArg Inv.inv hab7.symm)
        | exact hb_not_comm (by simpa using congrArg Inv.inv hab7.symm)
    · let u : Fin 8 → G := fun j => w ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
      have h8eq : (List.ofFn (fun j : Fin 8 => w ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod =
          u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7 := by simp [u, List.ofFn_succ, mul_assoc]
      rw [h8eq]
      by_cases hwrap_cancel : u 7 * u 0 = 1
      · intro hprod8
        have h6 : (List.ofFn (fun j : Fin 6 => w ⟨(((i.val + 1) % 16) + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod = 1 := by
          have heq6 : (List.ofFn (fun j : Fin 6 => w ⟨(((i.val + 1) % 16) + j.val) % 16, Nat.mod_lt _ (by omega)⟩)).prod =
              u 1 * u 2 * u 3 * u 4 * u 5 * u 6 := by
            simp only [u, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
              mul_one, Fin.val_zero, Fin.val_succ, mul_assoc]
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> try (congr 1; ext; dsimp; omega)
            congr 1 <;> (congr 1; ext; dsimp; omega)
          rw [heq6]
          have h1 : u 7 * (u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7) * (u 7)⁻¹ = 1 := by
            rw [hprod8, mul_one, mul_inv_cancel]
          calc u 1 * u 2 * u 3 * u 4 * u 5 * u 6
              = (u 7 * u 0) * (u 1 * u 2 * u 3 * u 4 * u 5 * u 6) * (u 7 * (u 7)⁻¹) := by
                rw [hwrap_cancel, mul_inv_cancel, one_mul, mul_one]
          _ = u 7 * (u 0 * u 1 * u 2 * u 3 * u 4 * u 5 * u 6 * u 7) * (u 7)⁻¹ := by group
          _ = 1 := h1
        exact hg7 _ (by simp) (by simp)
          (fun s hs => by simp only [List.mem_ofFn] at hs; obtain ⟨j, rfl⟩ := hs; exact hw_mem _)
          (fun k hk => by
            simp only [List.length_ofFn] at hk; simp only [List.getElem_ofFn]
            have := hw_nb ⟨((i.val + 1) % 16 + k) % 16, Nat.mod_lt _ (by omega)⟩
            have hidx : (⟨((i.val + 1) % 16 + (k + 1)) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) =
                ⟨(((i.val + 1) % 16 + k) % 16 + 1) % 16, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; omega
            rw [hidx]; exact this)
          h6
      · intro hprod8
        exact h8 (hword8_c8 u (fun j => hw_mem _) (fun j => by
          by_cases hj7 : j.val = 7
          · have hj_eq : j = 7 := Fin.ext hj7
            rw [hj_eq]; exact hwrap_cancel
          · have := hw_nb ⟨(i.val + j.val) % 16, Nat.mod_lt _ (by omega)⟩
            have hidx : (⟨(i.val + (j.val + 1) % 8) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) =
                ⟨((i.val + j.val) % 16 + 1) % 16, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; omega
            simpa [u, hidx] using this) hprod8)

end E64Wave10Agent3
