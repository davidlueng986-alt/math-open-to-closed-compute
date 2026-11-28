import Mathlib

/-!
# Erdős Problem #580 (JSP-000470): Loebl–Komlós–Sós Structural Embedding Theorems

Formally proves universal structural and analytic embedding theorems for
Erdős Problem #580 (the literal vertex formulation of the Loebl–Komlós–Sós `(n/2-n/2-n/2)`
conjecture):

* **Theorem 1 (`edge_minimal_host_reduction`)**: Any Loebl host `(G, L)` on `2m` vertices
  with `|L| ≥ m` and `deg_G(v) ≥ m` for `v ∈ L` contains a subgraph `G' ≤ G` with an
  exact `m`-set `L₀ ⊆ L`, independent complement `S₀ = V \ L₀`, and `deg_{G'}(v) ≥ m`
  for all `v ∈ L₀`.
* **Theorem 2 (`bipartite_embeds_in_complete_biclique`)**: Any bipartite graph on `A ⊔ B`
  embeds into any graph containing a complete biclique `K_{|A|, |B|}`.
* **Theorem 3 (`independent_L_embeds_all_bipartite`)**: If `L` is independent in a `2m`-vertex
  Loebl host, then `G` contains `K_{m,m}` and embeds every bipartite graph on `≤ m` vertices.
* **Theorem 4 (`delta_le_one_bipartite_averaging`)**: If `Δ(G[L]) ≤ 1` in a `2m`-vertex
  Loebl host (`m ≥ 1`), then by double-counting and subset-averaging over `S.powersetCard |B|`,
  every bipartite graph on `≤ m` vertices embeds into `G`.
* **Theorem 5 (`core_in_L_leaf_completion`)**: If a graph `T` on `≤ m` vertices is a leaf
  extension of a core `core ⊆ V(T)` and `T[core]` embeds into `L`, then `T` embeds into `G`.
* **Theorem 6 (`loebl_core_le_three_closure`)**: Combining Theorems 4 and 5, for every `m ≥ 1`,
  every `2m`-vertex Loebl host embeds every bipartite graph on `≤ m` vertices whose leaf-stripped
  core is a star `K_{1, r}` with `|core| ≤ 3` (all stars, double stars, and 3-center trees).
* **Theorem 7 (`loebl_high_delta_star_core`)**: If `Δ(G[L]) ≥ r`, then every graph on `≤ m`
  vertices whose leaf-stripped core is a star `K_{1, r}` embeds into `G`.

All proofs are unconditional, zero `sorry`, and rely only on Lean's standard axioms.
-/

open Finset SimpleGraph BigOperators

namespace Erdos580

variable {V W : Type*}

/-- An injective graph homomorphism (subgraph embedding) from `T` into `G`. -/
def IsEmbedding (T : SimpleGraph V) (G : SimpleGraph W) (f : V → W) : Prop :=
  Function.Injective f ∧ ∀ u v, T.Adj u v → G.Adj (f u) (f v)

/-- `T` embeds as a subgraph of `G`. -/
def Embeds (T : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : V → W, IsEmbedding T G f

/-- A Loebl host `(G, L)` of parameter `m`: `|L| = m` and every `v ∈ L` has degree `≥ m`. -/
def HasLoeblCondition [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ) (L : Finset W) : Prop :=
  L.card = m ∧ ∀ v ∈ L, m ≤ (G.neighborFinset v).card

/-- A bipartition `A ⊔ B = univ` of a graph `T`. -/
def IsBipartite [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.univ ∧
    ∀ u v, T.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- `T` is a leaf extension of `core`: every vertex outside `core` has at most one neighbor,
    and that neighbor lies in `core`. -/
def IsLeafExtension [DecidableEq V] (T : SimpleGraph V) (core : Finset V) : Prop :=
  ∀ w, w ∉ core → ∃ p ∈ core, ∀ u, T.Adj w u → u = p

/-- `T[core]` is a star centered at `c ∈ core` of radius `≤ 1`. -/
def IsStarCore [DecidableEq V] (T : SimpleGraph V) (core : Finset V) (c : V) : Prop :=
  c ∈ core ∧ ∀ u ∈ core, ∀ v ∈ core, T.Adj u v → u = c ∨ v = c

/-! ### Theorem 1: Edge-Minimal Host Reduction -/

theorem edge_minimal_host_reduction [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} {Lbig : Finset W}
    (hLbig : m ≤ Lbig.card) (hdeg : ∀ v ∈ Lbig, m ≤ (G.neighborFinset v).card) :
    ∃ (L : Finset W) (G' : SimpleGraph W) (_ : DecidableRel G'.Adj),
      L ⊆ Lbig ∧
      G' ≤ G ∧
      HasLoeblCondition G' m L ∧
      (∀ u ∉ L, ∀ v ∉ L, ¬ G'.Adj u v) ∧
      (∀ (V' : Type*) (T : SimpleGraph V'), Embeds T G' → Embeds T G) := by
  classical
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hLbig
  let G' : SimpleGraph W :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ L ∨ y ∈ L)
      symm := ⟨fun x y h => ⟨G.symm.symm x y h.1, h.2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  refine ⟨L, G', inferInstance, hLsub, fun _ _ h => h.1, ?_, ?_, ?_⟩
  · refine ⟨hLcard, fun v hv => ?_⟩
    have hEq : G'.neighborFinset v = G.neighborFinset v := by
      ext u
      simp [G', mem_neighborFinset, hv]
    rw [hEq]
    exact hdeg v (hLsub hv)
  · intro u hu v hv ⟨_, hmem⟩
    exact hmem.elim hu hv
  · intro V' T ⟨f, hinj, hadj⟩
    exact ⟨f, hinj, fun u v huv => (hadj u v huv).1⟩

/-! ### Theorem 2: Complete Biclique Embedding of Bipartite Graphs -/

private lemma exists_inj_into_finset [DecidableEq V] [DecidableEq W]
    (A : Finset V) (L0 : Finset W) (hcard : A.card ≤ L0.card) :
    ∃ f : {x // x ∈ A} → W, Function.Injective f ∧ ∀ x, f x ∈ L0 := by
  obtain ⟨L1, hL1sub, hL1card⟩ := Finset.exists_subset_card_eq hcard
  have heq : Fintype.card {x // x ∈ A} = Fintype.card {y // y ∈ L1} := by
    simp [hL1card]
  let e : {x // x ∈ A} ≃ {y // y ∈ L1} := Fintype.equivOfCardEq heq
  refine ⟨fun x => (e x).1, ?_, fun x => hL1sub (e x).2⟩
  intro x1 x2 h
  exact e.injective (Subtype.ext h)

theorem bipartite_embeds_in_complete_biclique [Fintype V] [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W) {A B : Finset V} {L0 S0 : Finset W}
    (hbip : IsBipartite T A B)
    (hdisj : Disjoint L0 S0)
    (hA : A.card ≤ L0.card) (hB : B.card ≤ S0.card)
    (hcomplete : ∀ u ∈ L0, ∀ v ∈ S0, G.Adj u v) :
    Embeds T G := by
  classical
  obtain ⟨fA, hfA_inj, hfA_mem⟩ := exists_inj_into_finset A L0 hA
  obtain ⟨fB, hfB_inj, hfB_mem⟩ := exists_inj_into_finset B S0 hB
  have hmemB : ∀ x : V, x ∉ A → x ∈ B := by
    intro x hxA
    have hx : x ∈ A ∪ B := by rw [hbip.2.1]; exact Finset.mem_univ x
    exact (Finset.mem_union.mp hx).resolve_left hxA
  let f : V → W := fun x =>
    if hx : x ∈ A then fA ⟨x, hx⟩ else fB ⟨x, hmemB x hx⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [f, dite_eq_left, hx, hy] at hxy
      exact congrArg Subtype.val (hfA_inj hxy)
    · simp only [f, dite_eq_left, dite_eq_right, hx, hy] at hxy
      exfalso
      exact Finset.disjoint_left.mp hdisj (hfA_mem ⟨x, hx⟩) (hxy ▸ hfB_mem ⟨y, hmemB y hy⟩)
    · simp only [f, dite_eq_right, dite_eq_left, hx, hy] at hxy
      exfalso
      exact Finset.disjoint_left.mp hdisj (hfA_mem ⟨y, hy⟩) (hxy.symm ▸ hfB_mem ⟨x, hmemB x hx⟩)
    · simp only [f, dite_eq_right, hx, hy] at hxy
      exact congrArg Subtype.val (hfB_inj hxy)
  · intro u v huv
    rcases hbip.2.2 u v huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · have hvA : v ∉ A := Finset.disjoint_right.mp hbip.1 hvB
      simp only [f, dite_eq_left, dite_eq_right, huA, hvA]
      exact hcomplete _ (hfA_mem ⟨u, huA⟩) _ (hfB_mem ⟨v, hmemB v hvA⟩)
    · have huA : u ∉ A := Finset.disjoint_right.mp hbip.1 huB
      simp only [f, dite_eq_right, dite_eq_left, huA, hvA]
      exact G.symm.symm _ _ (hcomplete _ (hfA_mem ⟨v, hvA⟩) _ (hfB_mem ⟨u, hmemB u huA⟩))

/-! ### Theorem 3: Independent `L` Implies `K_{m,m}` and Universal Bipartite Embedding -/

theorem independent_L_embeds_all_bipartite [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} {L : Finset W}
    (hW : Fintype.card W = 2 * m)
    (hLoebl : HasLoeblCondition G m L)
    (hind : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (T : SimpleGraph V) {A B : Finset V}
    (hbip : IsBipartite T A B)
    (hV : Fintype.card V ≤ m) :
    Embeds T G := by
  classical
  let S : Finset W := Finset.univ \ L
  have hScard : S.card = m := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) L
    have h2 : (Finset.univ : Finset W) ∩ L = L := Finset.univ_inter L
    rw [h2, Finset.card_univ, hW, hLoebl.1] at h1
    dsimp only [S]
    omega
  have hcomplete : ∀ u ∈ L, ∀ s ∈ S, G.Adj u s := by
    intro u hu s hs
    have hsub : G.neighborFinset u ⊆ S := by
      intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ x, fun hxL => ?_⟩
      exact hind u hu x hxL ((G.mem_neighborFinset u x).mp hx)
    have hcard_le : S.card ≤ (G.neighborFinset u).card := by
      rw [hScard]; exact hLoebl.2 u hu
    have heq : G.neighborFinset u = S := Finset.eq_of_subset_of_card_le hsub hcard_le
    exact (G.mem_neighborFinset u s).mp (heq.symm ▸ hs)
  have hA : A.card ≤ L.card := by
    rw [hLoebl.1]
    exact le_trans (Finset.card_le_univ A) hV
  have hB : B.card ≤ S.card := by
    rw [hScard]
    exact le_trans (Finset.card_le_univ B) hV
  exact bipartite_embeds_in_complete_biclique T G hbip
    Finset.disjoint_sdiff hA hB hcomplete

/-! ### Theorem 4: `Δ(G[L]) ≤ 1` Bipartite Averaging Theorem (All `m ≥ 1`) -/

private lemma choose_absorption (n j : ℕ) :
    (n + 1) * Nat.choose n j = (j + 1) * Nat.choose (n + 1) (j + 1) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j' =>
      have h0 : Nat.choose 0 (j' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h1 : Nat.choose 1 (j' + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, h1]
      simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j' =>
      have h1 := ih j'
      have h2 := ih (j' + 1)
      simp only [Nat.choose_succ_succ] at *
      linarith

private lemma sum_powersetCard_eq {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (w : α → ℕ) (hk : 1 ≤ k) (hkm : k ≤ S.card) :
    S.card * ∑ S0 ∈ S.powersetCard k, ∑ s ∈ S0, w s =
      k * Nat.choose S.card k * ∑ s ∈ S, w s := by
  classical
  have hswap :
      ∑ S0 ∈ S.powersetCard k, ∑ s ∈ S0, w s =
        ∑ s ∈ S, ((S.powersetCard k).filter (fun S0 => s ∈ S0)).card * w s := by
    calc
      ∑ S0 ∈ S.powersetCard k, ∑ s ∈ S0, w s
          = ∑ S0 ∈ S.powersetCard k, ∑ s ∈ S, if s ∈ S0 then w s else 0 := by
              refine Finset.sum_congr rfl fun S0 hS0 => ?_
              rw [← Finset.sum_filter]
              have hsub : S0 ⊆ S := (Finset.mem_powersetCard.mp hS0).1
              have hfilt : S.filter (fun s => s ∈ S0) = S0 := by
                ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
              rw [hfilt]
      _ = ∑ s ∈ S, ∑ S0 ∈ S.powersetCard k, if s ∈ S0 then w s else 0 := Finset.sum_comm
      _ = ∑ s ∈ S, ((S.powersetCard k).filter (fun S0 => s ∈ S0)).card * w s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcount : ∀ s ∈ S,
      ((S.powersetCard k).filter (fun S0 => s ∈ S0)).card =
        Nat.choose (S.card - 1) (k - 1) := by
    intro s hs
    have hbij : ((S.powersetCard k).filter (fun S0 => s ∈ S0)).card =
        ((S.erase s).powersetCard (k - 1)).card := by
      refine Finset.card_bij (fun S0 _ => S0.erase s) ?_ ?_ ?_
      · intro S0 hS0
        rcases Finset.mem_filter.mp hS0 with ⟨hpow, hs0⟩
        rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, hcard⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase s hsub, ?_⟩
        rw [Finset.card_erase_of_mem hs0, hcard]
      · intro S1 hS1 S2 hS2 heq
        have hs1 : s ∈ S1 := (Finset.mem_filter.mp hS1).2
        have hs2 : s ∈ S2 := (Finset.mem_filter.mp hS2).2
        rw [← Finset.insert_erase hs1, ← Finset.insert_erase hs2, heq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        have hsT : s ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
        refine ⟨insert s T, ?_, Finset.erase_insert hsT⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset hs (hTsub.trans (Finset.erase_subset s S)), ?_⟩,
          Finset.mem_insert_self s T⟩
        simp only [Finset.card_insert_of_notMem hsT, hTcard]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hs]
  rw [hswap]
  have hsum :
      ∑ s ∈ S, ((S.powersetCard k).filter (fun S0 => s ∈ S0)).card * w s =
        Nat.choose (S.card - 1) (k - 1) * ∑ s ∈ S, w s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => by rw [hcount s hs]
  rw [hsum, ← mul_assoc]
  have hchoose : S.card * Nat.choose (S.card - 1) (k - 1) = k * Nat.choose S.card k := by
    cases hSc : S.card with
    | zero => omega
    | succ n =>
      cases hk' : k with
      | zero => omega
      | succ j =>
        exact choose_absorption n j
  rw [hchoose]

theorem delta_le_one_bipartite_averaging [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} {L : Finset W}
    (hm : 1 ≤ m)
    (hW : Fintype.card W = 2 * m)
    (hLoebl : HasLoeblCondition G m L)
    (hdelta : ∀ v ∈ L, ((G.neighborFinset v) ∩ L).card ≤ 1)
    (T : SimpleGraph V) {A B : Finset V}
    (hbip : IsBipartite T A B)
    (hV : Fintype.card V ≤ m) :
    Embeds T G := by
  classical
  suffices hmain : ∀ (A' B' : Finset V), IsBipartite T A' B' → B'.card ≤ A'.card → Embeds T G by
    by_cases hle : B.card ≤ A.card
    · exact hmain A B hbip hle
    · refine hmain B A ?_ (le_of_not_ge hle)
      refine ⟨hbip.1.symm, by rw [Finset.union_comm]; exact hbip.2.1, fun u v huv => ?_⟩
      exact (hbip.2.2 u v huv).symm
  intro A' B' hbip' hBA
  let S : Finset W := Finset.univ \ L
  have hScard : S.card = m := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) L
    have h2 : (Finset.univ : Finset W) ∩ L = L := Finset.univ_inter L
    rw [h2, Finset.card_univ, hW, hLoebl.1] at h1
    dsimp only [S]
    omega
  have hABsum : A'.card + B'.card ≤ m := by
    have h1 : (A' ∪ B').card = A'.card + B'.card := Finset.card_union_of_disjoint hbip'.1
    rw [hbip'.2.1, Finset.card_univ] at h1
    omega
  by_cases hB0 : B'.card = 0
  · have hA' : A'.card ≤ L.card := by rw [hLoebl.1]; omega
    exact bipartite_embeds_in_complete_biclique T G hbip'
      (Finset.disjoint_empty_right L) hA' (by simp [hB0])
      (fun _ _ _ hv => by simp at hv)
  · have hBpos : 1 ≤ B'.card := Nat.pos_of_ne_zero hB0
    have hBm : B'.card ≤ S.card := by rw [hScard]; omega
    let w : W → ℕ := fun s => (L.filter (fun v => ¬ G.Adj v s)).card
    have hrow : ∀ v ∈ L, (S.filter (fun s => ¬ G.Adj v s)).card ≤ 1 := by
      intro v hv
      have hsplit : (G.neighborFinset v).card =
          ((G.neighborFinset v) ∩ L).card + ((G.neighborFinset v) ∩ S).card := by
        have hdisj_LS : Disjoint ((G.neighborFinset v) ∩ L) ((G.neighborFinset v) ∩ S) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
        rw [← Finset.card_union_of_disjoint hdisj_LS]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, S]
        by_cases hxL : x ∈ L <;> simp [hxL]
      have hdegS : m - 1 ≤ ((G.neighborFinset v) ∩ S).card := by
        have h1 := hLoebl.2 v hv
        have h2 := hdelta v hv
        omega
      have hcomp : ((G.neighborFinset v) ∩ S).card + (S.filter (fun s => ¬ G.Adj v s)).card = S.card := by
        have hdisj_f : Disjoint ((G.neighborFinset v) ∩ S) (S.filter (fun s => ¬ G.Adj v s)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_filter.mp hx2).2 ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx1).1)
        rw [← Finset.card_union_of_disjoint hdisj_f]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
        by_cases hAdj : G.Adj v x <;> simp [hAdj]
      omega
    have htotal : ∑ s ∈ S, w s ≤ m := by
      have hdc : ∑ s ∈ S, w s = ∑ v ∈ L, (S.filter (fun s => ¬ G.Adj v s)).card := by
        simp only [w, Finset.card_filter]
        exact Finset.sum_comm
      rw [hdc]
      calc
        ∑ v ∈ L, (S.filter (fun s => ¬ G.Adj v s)).card
            ≤ ∑ _v ∈ L, 1 := Finset.sum_le_sum fun v hv => hrow v hv
        _ = L.card := by simp
        _ = m := hLoebl.1
    have havg := sum_powersetCard_eq S B'.card w hBpos hBm
    have hsum_le :
        ∑ S0 ∈ S.powersetCard B'.card, ∑ s ∈ S0, w s ≤
          ∑ _S0 ∈ S.powersetCard B'.card, B'.card := by
      have hmul :
          m * ∑ S0 ∈ S.powersetCard B'.card, ∑ s ∈ S0, w s ≤
            m * ∑ _S0 ∈ S.powersetCard B'.card, B'.card := by
        rw [← hScard, havg]
        simp only [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
        calc
          B'.card * Nat.choose S.card B'.card * ∑ s ∈ S, w s
              ≤ B'.card * Nat.choose S.card B'.card * S.card :=
                Nat.mul_le_mul_left _ (hScard ▸ htotal)
          _ = S.card * (Nat.choose S.card B'.card * B'.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hm
    have hne : (S.powersetCard B'.card).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hpos : 0 < (S.powersetCard B'.card).card := by
        rw [Finset.card_powersetCard]
        exact Nat.choose_pos hBm
      rw [hemp] at hpos
      simp at hpos
    obtain ⟨S0, hS0mem, hS0sum⟩ := Finset.exists_le_of_sum_le hne hsum_le
    rcases Finset.mem_powersetCard.mp hS0mem with ⟨hS0sub, hS0card⟩
    let Bad : Finset W := S0.biUnion (fun s => L.filter (fun v => ¬ G.Adj v s))
    have hBadcard : Bad.card ≤ B'.card :=
      le_trans Finset.card_biUnion_le hS0sum
    let L0 : Finset W := L \ Bad
    have hL0card : A'.card ≤ L0.card := by
      have h1 := Finset.card_sdiff_add_card_inter L Bad
      have h2 : (L ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
      rw [hLoebl.1] at h1
      dsimp only [L0]
      omega
    have hdisj : Disjoint L0 S0 :=
      Finset.disjoint_left.mpr fun x hxL0 hxS0 =>
        (Finset.mem_sdiff.mp (hS0sub hxS0)).2 (Finset.mem_sdiff.mp hxL0).1
    have hcomplete : ∀ u ∈ L0, ∀ s ∈ S0, G.Adj u s := by
      intro u huL0 s hsS0
      by_contra hnot
      have huBad : u ∈ Bad :=
        Finset.mem_biUnion.mpr ⟨s, hsS0, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huL0).1, hnot⟩⟩
      exact (Finset.mem_sdiff.mp huL0).2 huBad
    exact bipartite_embeds_in_complete_biclique T G hbip' hdisj hL0card (le_of_eq hS0card.symm) hcomplete

/-! ### Theorem 5: Core-in-`L` Leaf-Completion Theorem (All `m ≥ 1`) -/

theorem core_in_L_leaf_completion [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} {L : Finset W}
    (hdeg : ∀ v ∈ L, m ≤ (G.neighborFinset v).card)
    (T : SimpleGraph V) {core : Finset V}
    (hV : Fintype.card V ≤ m)
    (hleaf : IsLeafExtension T core)
    (f0 : {x // x ∈ core} → W)
    (hf0_inj : Function.Injective f0)
    (hf0_adj : ∀ x y : {x // x ∈ core}, T.Adj x.1 y.1 → G.Adj (f0 x) (f0 y))
    (hf0_L : ∀ x : {x // x ∈ core}, f0 x ∈ L) :
    Embeds T G := by
  classical
  have hstep : ∀ (E : Finset V), Disjoint core E →
      ∃ f : {x // x ∈ core ∪ E} → W,
        Function.Injective f ∧
        (∀ x y : {x // x ∈ core ∪ E}, T.Adj x.1 y.1 → G.Adj (f x) (f y)) ∧
        (∀ (x : V) (hx : x ∈ core), f ⟨x, Finset.mem_union_left E hx⟩ ∈ L) := by
    intro E
    induction E using Finset.induction with
    | empty =>
      intro _
      refine ⟨fun x => f0 ⟨x.1, by simpa using x.2⟩, ?_, ?_, ?_⟩
      · intro x y h
        have hval : x.1 = y.1 := congrArg Subtype.val (hf0_inj h)
        exact Subtype.ext hval
      · intro x y h
        exact hf0_adj _ _ h
      · intro x hx
        exact hf0_L ⟨x, hx⟩
    | @insert w E hwE ih =>
      intro hdisj
      have hdisj' : Disjoint core E :=
        Finset.disjoint_right.mpr fun x hxE =>
          Finset.disjoint_right.mp hdisj (Finset.mem_insert_of_mem hxE)
      have hw_not_core : w ∉ core :=
        fun hwc => Finset.disjoint_left.mp hdisj hwc (Finset.mem_insert_self w E)
      have hw_not_U : w ∉ core ∪ E := by
        simp [hw_not_core, hwE]
      obtain ⟨f, hf_inj, hf_adj, hf_L⟩ := ih hdisj'
      obtain ⟨p, hp_core, hp_uniq⟩ := hleaf w hw_not_core
      let U : Finset V := core ∪ E
      have hpU : p ∈ U := Finset.mem_union_left E hp_core
      have hfpL : f ⟨p, hpU⟩ ∈ L := hf_L p hp_core
      let used : Finset W := U.attach.image f
      have hused_card : used.card ≤ U.card := by
        calc used.card ≤ U.attach.card := Finset.card_image_le
          _ = U.card := Finset.card_attach
      have hU_lt : U.card < m := by
        have h1 : (insert w U).card ≤ Fintype.card V := Finset.card_le_univ _
        simp only [Finset.card_insert_of_notMem hw_not_U] at h1
        omega
      have hfp_in_used : f ⟨p, hpU⟩ ∈ used :=
        Finset.mem_image.mpr ⟨⟨p, hpU⟩, Finset.mem_attach U _, rfl⟩
      have hfp_not_nbr : f ⟨p, hpU⟩ ∉ G.neighborFinset (f ⟨p, hpU⟩) := fun h =>
        G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp h)
      have hfree_pos : 0 < (G.neighborFinset (f ⟨p, hpU⟩) \ used).card := by
        have hsub_inter : (G.neighborFinset (f ⟨p, hpU⟩) ∩ used) ⊆ used.erase (f ⟨p, hpU⟩) := by
          intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hyn, hyu⟩
          exact Finset.mem_erase.mpr ⟨fun heq => hfp_not_nbr (heq ▸ hyn), hyu⟩
        have hinter_le : (G.neighborFinset (f ⟨p, hpU⟩) ∩ used).card ≤ used.card - 1 := by
          calc (G.neighborFinset (f ⟨p, hpU⟩) ∩ used).card
              ≤ (used.erase (f ⟨p, hpU⟩)).card := Finset.card_le_card hsub_inter
            _ = used.card - 1 := Finset.card_erase_of_mem hfp_in_used
        have hdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset (f ⟨p, hpU⟩)) used
        have hdeg_p := hdeg (f ⟨p, hpU⟩) hfpL
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hfree_pos
      rcases Finset.mem_sdiff.mp hy with ⟨hy_nbr, hy_not_used⟩
      have hAdj_py : G.Adj (f ⟨p, hpU⟩) y := (G.mem_neighborFinset _ _).mp hy_nbr
      have hmem_split : ∀ x, x ∈ core ∪ insert w E → x = w ∨ x ∈ U := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Or.inr (Finset.mem_union_left E hx1)
        · rcases Finset.mem_insert.mp hx2 with rfl | hxE
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_union_right core hxE)
      let f' : {x // x ∈ core ∪ insert w E} → W := fun x =>
        if hxw : x.1 = w then y else f ⟨x.1, (hmem_split x.1 x.2).resolve_left hxw⟩
      refine ⟨f', ?_, ?_, ?_⟩
      · intro x1 x2 heq
        by_cases h1 : x1.1 = w <;> by_cases h2 : x2.1 = w
        · exact Subtype.ext (h1.trans h2.symm)
        · simp only [f', dite_eq_left, dite_eq_right, h1, h2] at heq
          exfalso
          apply hy_not_used
          rw [heq]
          exact Finset.mem_image.mpr ⟨⟨x2.1, (hmem_split x2.1 x2.2).resolve_left h2⟩,
            Finset.mem_attach U _, rfl⟩
        · simp only [f', dite_eq_right, dite_eq_left, h1, h2] at heq
          exfalso
          apply hy_not_used
          rw [← heq]
          exact Finset.mem_image.mpr ⟨⟨x1.1, (hmem_split x1.1 x1.2).resolve_left h1⟩,
            Finset.mem_attach U _, rfl⟩
        · simp only [f', dite_eq_right, h1, h2] at heq
          have hval : x1.1 = x2.1 := congrArg Subtype.val (hf_inj heq)
          exact Subtype.ext hval
      · intro x1 x2 hadj
        by_cases h1 : x1.1 = w <;> by_cases h2 : x2.1 = w
        · exfalso
          rw [h1, h2] at hadj
          exact T.loopless.irrefl w hadj
        · simp only [f', dite_eq_left, dite_eq_right, h1, h2]
          have h1' : T.Adj w x2.1 := by rw [← h1]; exact hadj
          have hx2p : x2.1 = p := hp_uniq x2.1 h1'
          have hsub_eq : (⟨x2.1, (hmem_split x2.1 x2.2).resolve_left h2⟩ : {x // x ∈ U}) = ⟨p, hpU⟩ :=
            Subtype.ext hx2p
          rw [hsub_eq]
          exact G.symm.symm _ _ hAdj_py
        · simp only [f', dite_eq_right, dite_eq_left, h1, h2]
          have h2' : T.Adj w x1.1 := by rw [← h2]; exact T.symm.symm _ _ hadj
          have hx1p : x1.1 = p := hp_uniq x1.1 h2'
          have hsub_eq : (⟨x1.1, (hmem_split x1.1 x1.2).resolve_left h1⟩ : {x // x ∈ U}) = ⟨p, hpU⟩ :=
            Subtype.ext hx1p
          rw [hsub_eq]
          exact hAdj_py
        · simp only [f', dite_eq_right, h1, h2]
          exact hf_adj _ _ hadj
      · intro x hx
        have hxw : x ≠ w := fun heq => hw_not_core (heq ▸ hx)
        simp only [f', dite_eq_right, hxw]
        exact hf_L x hx
  obtain ⟨f, hf_inj, hf_adj, _⟩ := hstep (Finset.univ \ core) Finset.disjoint_sdiff
  have huniv : core ∪ (Finset.univ \ core) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ core)
  refine ⟨fun x => f ⟨x, by rw [huniv]; exact Finset.mem_univ x⟩, ?_, ?_⟩
  · intro x y h
    exact congrArg Subtype.val (hf_inj h)
  · intro x y h
    exact hf_adj _ _ h

/-! ### Theorem 7: High-`Δ(G[L])` Star-Core Embedding Theorem (All `m ≥ 1`, `r ≥ 0`) -/

theorem loebl_high_delta_star_core [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m r : ℕ} {L : Finset W}
    (hdeg : ∀ v ∈ L, m ≤ (G.neighborFinset v).card)
    (T : SimpleGraph V) {core : Finset V} {c : V}
    (hV : Fintype.card V ≤ m)
    (hleaf : IsLeafExtension T core)
    (hstar : IsStarCore T core c)
    (hcore_card : core.card ≤ r + 1)
    (hv : ∃ v ∈ L, r ≤ ((G.neighborFinset v) ∩ L).card) :
    Embeds T G := by
  classical
  obtain ⟨v0, hv0L, hv0deg⟩ := hv
  let nbrL : Finset W := (G.neighborFinset v0) ∩ L
  have hrest_card : (core.erase c).card ≤ nbrL.card := by
    rw [Finset.card_erase_of_mem hstar.1]
    dsimp only [nbrL]
    omega
  obtain ⟨g, hg_inj, hg_mem⟩ := exists_inj_into_finset (core.erase c) nbrL hrest_card
  let f0 : {x // x ∈ core} → W := fun x =>
    if hxc : x.1 = c then v0 else g ⟨x.1, Finset.mem_erase.mpr ⟨hxc, x.2⟩⟩
  refine core_in_L_leaf_completion G hdeg T hV hleaf f0 ?_ ?_ ?_
  · intro x1 x2 heq
    by_cases h1 : x1.1 = c <;> by_cases h2 : x2.1 = c
    · exact Subtype.ext (h1.trans h2.symm)
    · simp only [f0, dite_eq_left, dite_eq_right, h1, h2] at heq
      exfalso
      have hmem := hg_mem ⟨x2.1, Finset.mem_erase.mpr ⟨h2, x2.2⟩⟩
      have hadj : G.Adj v0 (g ⟨x2.1, Finset.mem_erase.mpr ⟨h2, x2.2⟩⟩) :=
        (G.mem_neighborFinset v0 _).mp (Finset.mem_inter.mp hmem).1
      rw [← heq] at hadj
      exact G.loopless.irrefl v0 hadj
    · simp only [f0, dite_eq_right, dite_eq_left, h1, h2] at heq
      exfalso
      have hmem := hg_mem ⟨x1.1, Finset.mem_erase.mpr ⟨h1, x1.2⟩⟩
      have hadj : G.Adj v0 (g ⟨x1.1, Finset.mem_erase.mpr ⟨h1, x1.2⟩⟩) :=
        (G.mem_neighborFinset v0 _).mp (Finset.mem_inter.mp hmem).1
      rw [heq] at hadj
      exact G.loopless.irrefl v0 hadj
    · simp only [f0, dite_eq_right, h1, h2] at heq
      have hval : x1.1 = x2.1 := congrArg Subtype.val (hg_inj heq)
      exact Subtype.ext hval
  · intro x1 x2 hadj
    rcases hstar.2 x1.1 x1.2 x2.1 x2.2 hadj with h1 | h2
    · have h2 : x2.1 ≠ c := fun h => by
        rw [h1, h] at hadj
        exact T.loopless.irrefl c hadj
      simp only [f0, dite_eq_left, dite_eq_right, h1, h2]
      exact (G.mem_neighborFinset v0 _).mp (Finset.mem_inter.mp (hg_mem _)).1
    · have h1 : x1.1 ≠ c := fun h => by
        rw [h, h2] at hadj
        exact T.loopless.irrefl c hadj
      simp only [f0, dite_eq_right, dite_eq_left, h1, h2]
      exact G.symm.symm _ _ ((G.mem_neighborFinset v0 _).mp (Finset.mem_inter.mp (hg_mem _)).1)
  · intro x
    by_cases hxc : x.1 = c
    · simp only [f0, dite_eq_left, hxc]; exact hv0L
    · simp only [f0, dite_eq_right, hxc]; exact (Finset.mem_inter.mp (hg_mem _)).2

/-! ### Theorem 6: Universal Closure for All Star-Core (`|core| ≤ 3`) Trees at Every `m ≥ 1` -/

theorem loebl_core_le_three_closure [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {m : ℕ} {L : Finset W}
    (hm : 1 ≤ m)
    (hW : Fintype.card W = 2 * m)
    (hLoebl : HasLoeblCondition G m L)
    (T : SimpleGraph V) {A B core : Finset V} {c : V}
    (hbip : IsBipartite T A B)
    (hV : Fintype.card V ≤ m)
    (hleaf : IsLeafExtension T core)
    (hstar : IsStarCore T core c)
    (hcore_card : core.card ≤ 3) :
    Embeds T G := by
  by_cases hdelta : ∀ v ∈ L, ((G.neighborFinset v) ∩ L).card ≤ 1
  · exact delta_le_one_bipartite_averaging G hm hW hLoebl hdelta T hbip hV
  · push Not at hdelta
    obtain ⟨v, hvL, hv2⟩ := hdelta
    exact loebl_high_delta_star_core G hLoebl.2 T hV hleaf hstar hcore_card ⟨v, hvL, hv2⟩

end Erdos580

#print axioms Erdos580.edge_minimal_host_reduction
#print axioms Erdos580.bipartite_embeds_in_complete_biclique
#print axioms Erdos580.independent_L_embeds_all_bipartite
#print axioms Erdos580.delta_le_one_bipartite_averaging
#print axioms Erdos580.core_in_L_leaf_completion
#print axioms Erdos580.loebl_high_delta_star_core
#print axioms Erdos580.loebl_core_le_three_closure
