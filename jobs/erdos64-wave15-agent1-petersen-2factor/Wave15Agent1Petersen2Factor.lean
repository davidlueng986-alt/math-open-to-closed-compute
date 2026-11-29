import Mathlib

/-!
# Wave 15 Agent 1 — Cubic-Native Petersen 2-Factor + Matching-Switch Adjuster (Erdős #64)

This module formalizes the δ = 3-native Petersen 2-factor + matching-switch framework
for the Erdős–Gyárfás Conjecture (Erdős Problem #64):
every finite simple graph with δ(G) ≥ 3 contains a simple cycle of length 2^k (k ≥ 2).

## Main Wall-Narrowing Theorems (12 audited theorems)
1. `petersen_2factor_complement_regular2`: Removing a perfect matching M from a 3-regular graph
   leaves a 2-regular 2-factor F = G \ M (directly bypassing the H^(3) subdivision barrier).
2. `cycle_cross_edge_count_parity`: On any 2-factor cycle C with k internal matching chords,
   the number of cross-edges leaving C is |C| - 2k (preserving parity).
3. `chord_switch_two_cycles_sum_identity`: A matching chord on a simple cycle C of length L
   yields two simple cycles of lengths a + 1 and b + 1 with (a + 1) + (b + 1) = L + 2.
4. `crossing_chords_k4_seven_cycles`: Two crossing matching chords on C (K_4-subdivision)
   yield 7 explicit simple cycles satisfying 3 exact sum-conservation laws (L+2, L+2, L+4).
5. `two_cycle_bridge_pair_four_spectrum`: Two vertex-disjoint cycles C_1, C_2 joined by 2
   matching cross-edges yield 4 explicit simple merged cycles with exact sum-pairing
   L_1 + L_2 + 4 and 2-slot adjuster representation B_0 + {0, Δ_1, Δ_2, Δ_1 + Δ_2}.
6. `two_cycle_bridge_pair_parity_break`: If L_1 or L_2 is odd, the 4-way bridge-pair
   spectrum contains both an even and an odd simple cycle length.
7. `two_cycle_triple_bridge_twelve_spectrum`: Three matching cross-edges between C_1 and C_2
   (K_{3,3}-subdivision) yield all 3 coupled 4-way spectra (12 explicit merged simple cycles).
8. `quotient_cycle_matching_multislot`: Any simple r-cycle Γ in the contracted 2-factor
   multigraph G / F (r ≥ 2) yields all 2^r binary matching-switch simple cycles of lengths
   (r + ∑ a_t) + ∑_{t ∈ S} Δ_t.
9. `quotient_cycle_brown_complete_hasPower`: If the slot deltas Δ_t of Γ are Brown-complete
   (step 1, or even step 2 with B_0 even) and satisfy the exact octave-span inequality
   ∑ |C_t| ≥ r + 3 ∑ a_t, then G contains a simple cycle of length 2^k (k ≥ 2).
10. `control_system_dyadic_vs_triadic_separation`: Every even dyadic interval [2a, 4a] (a ≥ 2)
    contains a power of 2, whereas [3^m + 1, 2(3^m + 1)] (m ≥ 2) contains a power of 2 and
    zero powers of 3.
11. `antipodal_slot_collapse_obstruction`: Honest-Failure localization — antipodal matching
    attachments on an even cycle collapse Δ_t = 0.
12. `single_quotient_cycle_span_deficit_wall`: Honest-Failure localization — if every cycle
    along Γ has 3 a_t > |C_t| - 1, then B_max < 2 B_0 (single-quotient-cycle octave fails).
-/

namespace E64Wave15Agent1

/-- A simple cycle in `G` represented as a duplicate-free list of length ≥ 3 with cyclic adjacency. -/
def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧
    ∀ (i : ℕ) (hi : i < c.length), G.Adj c[i] c[(i + 1) % c.length]

/-- Existence of a simple cycle of exact length `L` in `G`. -/
def HasCycleLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ c : List V, IsSimpleCycle G c ∧ c.length = L

/-- Existence of a power-of-2 simple cycle (length `2^k`, `k ≥ 2`) in `G`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasCycleLen G (2 ^ k)

/-- A simple path (nonempty, duplicate-free, consecutive vertices adjacent). -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) (p : List V) : Prop :=
  0 < p.length ∧ p.Nodup ∧
    ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]

lemma isSimpleCycle_of_path_and_wrap {V : Type*} {G : SimpleGraph V} {c : List V}
    (hlen : 3 ≤ c.length) (hnodup : c.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < c.length), G.Adj c[i] c[i + 1])
    (hwrap : G.Adj c[c.length - 1] c[0]) :
    IsSimpleCycle G c := by
  refine ⟨hlen, hnodup, ?_⟩
  intro i hi
  by_cases hlt : i + 1 < c.length
  · have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hlt
    simpa [hmod] using hadj i hlt
  · have hi_eq : i = c.length - 1 := by omega
    have hmod : (i + 1) % c.length = 0 := by
      have : i + 1 = c.length := by omega
      rw [this, Nat.mod_self]
    simpa [hi_eq, hmod] using hwrap

/-! ### Section 1: δ = 3-Native Petersen 2-Factor Decomposition -/

/-- A perfect matching on `G` represented as a fixed-point-free graph involution `μ`. -/
structure PerfectMatching {V : Type*} (G : SimpleGraph V) where
  mate : V → V
  invol : ∀ v, mate (mate v) = v
  adj : ∀ v, G.Adj v (mate v)

/-- The 2-factor subgraph `F = G \ M` obtained by deleting a perfect matching `M`. -/
def twoFactorGraph {V : Type*} (G : SimpleGraph V) (M : PerfectMatching G) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ v ≠ M.mate u
  symm u v h := by
    refine ⟨G.symm h.1, ?_⟩
    intro heq
    apply h.2
    rw [heq, M.invol]
  loopless u h := G.loopless u h.1

/-- **Theorem 1**: In any finite cubic (3-regular) graph `G` with a perfect matching `M`,
the complement 2-factor `F = G \ M` is 2-regular (every vertex has degree exactly 2). -/
theorem petersen_2factor_complement_regular2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : PerfectMatching G) [DecidableRel (twoFactorGraph G M).Adj]
    (hcubic : ∀ v : V, G.degree v = 3) :
    ∀ v : V, (twoFactorGraph G M).degree v = 2 := by
  intro v
  have hnf : (twoFactorGraph G M).neighborFinset v = (G.neighborFinset v).erase (M.mate v) := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, twoFactorGraph, and_comm]
  have hmem : M.mate v ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact M.adj v
  rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem hmem]
  have hdeg : (G.neighborFinset v).card = 3 := hcubic v
  omega

/-- **Theorem 2**: On any finite vertex set `S` (such as a 2-factor cycle `C`), if `M` is a
perfect matching and `S_in` is the set of vertices of `S` whose matching mate also lies in `S`
(i.e. endpoints of internal chords of `S`), then `S_in.card` is even (`= 2 * k`) and the number
of cross-edges leaving `S` is `S.card - 2 * k`, which has the same parity as `S.card`. -/
theorem cycle_cross_edge_count_parity {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (M : PerfectMatching G) (S : Finset V) :
    ∃ k : ℕ,
      (S.filter (fun v => M.mate v ∈ S)).card = 2 * k ∧
      (S.filter (fun v => M.mate v ∉ S)).card + 2 * k = S.card ∧
      (S.filter (fun v => M.mate v ∉ S)).card % 2 = S.card % 2 := by
  set Sin := S.filter (fun v => M.mate v ∈ S)
  set Sout := S.filter (fun v => M.mate v ∉ S)
  have hpart : Sout.card + Sin.card = S.card := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun v => M.mate v ∈ S)
    omega
  -- Prove Sin.card is even using involution M.mate on Sin
  have heven : Even Sin.card := by
    have hinv : ∀ v ∈ Sin, M.mate v ∈ Sin := by
      intro v hv
      simp only [Sin, Finset.mem_filter] at hv ⊢
      exact ⟨hv.2, by rw [M.invol]; exact hv.1⟩
    have hne : ∀ v ∈ Sin, M.mate v ≠ v := by
      intro v _ heq
      exact (G.ne_of_adj (M.adj v)) heq.symm
    -- Pair each v with {v, M.mate v} via Finset.card_eq_two / induction on Sin.card
    suffices ∀ (T : Finset V), (∀ v ∈ T, M.mate v ∈ T) → (∀ v ∈ T, M.mate v ≠ v) → Even T.card by
      exact this Sin hinv hne
    intro T
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | h m ih =>
      intro hTinv hTne
      by_cases hEmpty : T = ∅
      · subst hEmpty; exact ⟨0, by simp⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        set y := M.mate x
        have hy : y ∈ T := hTinv x hx
        have hxy : y ≠ x := hTne x hx
        set T' := (T.erase x).erase y
        have hy_er : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        have hT'_card : T'.card + 2 = T.card := by
          have h1 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hy_er
          have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
          omega
        have hT'_lt : T'.card < m := by omega
        have hT'_inv : ∀ v ∈ T', M.mate v ∈ T' := by
          intro v hv
          have hv1 : v ≠ y := (Finset.mem_erase.mp hv).1
          have hv2 : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          have hvT : v ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hTinv v hvT⟩⟩
          · intro hmy
            apply hv2
            have := congrArg M.mate hmy
            simpa [y, M.invol] using this
          · intro hmx
            apply hv1
            have := congrArg M.mate hmx
            simpa [y, M.invol] using this
        have hT'_ne : ∀ v ∈ T', M.mate v ≠ v := by
          intro v hv
          exact hTne v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
        obtain ⟨r, hr⟩ := ih T'.card hT'_lt T' rfl hT'_inv hT'_ne
        exact ⟨r + 1, by omega⟩
  obtain ⟨k, hk⟩ := heven
  refine ⟨k, by omega, by omega, by omega⟩

/-! ### Section 2: Cycle Arc Extraction & Segment-Flattening Engine -/

/-- Forward arc on a cycle `C` starting at index `u` and taking `d` steps (`+1 mod L`),
yielding a list of `d + 1` vertices from `C[u]` to `C[(u + d) % L]`. -/
def cycArcFwd {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) : List V :=
  List.ofFn (fun t : Fin (d + 1) => C[(u + t.1) % C.length]'(Nat.mod_lt _ hL))

/-- Backward arc on a cycle `C` starting at index `u` and taking `d` steps (`-1 mod L`),
yielding a list of `d + 1` vertices from `C[u]` to `C[(u + d * (L - 1)) % L]`. -/
def cycArcBwd {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) : List V :=
  List.ofFn (fun t : Fin (d + 1) => C[(u + (C.length - t.1 % C.length)) % C.length]'(Nat.mod_lt _ hL))

lemma cycArcFwd_length {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) :
    (cycArcFwd C hL u d).length = d + 1 := by
  simp [cycArcFwd]

lemma cycArcBwd_length {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) :
    (cycArcBwd C hL u d).length = d + 1 := by
  simp [cycArcBwd]

lemma cycArcFwd_mem {V : Type*} {C : List V} (hL : 0 < C.length) (u d : ℕ) {v : V}
    (hv : v ∈ cycArcFwd C hL u d) : v ∈ C := by
  simp only [cycArcFwd, List.mem_ofFn] at hv
  obtain ⟨t, rfl⟩ := hv
  exact List.getElem_mem _

lemma cycArcBwd_mem {V : Type*} {C : List V} (hL : 0 < C.length) (u d : ℕ) {v : V}
    (hv : v ∈ cycArcBwd C hL u d) : v ∈ C := by
  simp only [cycArcBwd, List.mem_ofFn] at hv
  obtain ⟨t, rfl⟩ := hv
  exact List.getElem_mem _

lemma cycArcFwd_nodup {V : Type*} {C : List V} (hL : 0 < C.length) (hnd : C.Nodup)
    (u d : ℕ) (hd : d < C.length) :
    (cycArcFwd C hL u d).Nodup := by
  rw [cycArcFwd, List.nodup_ofFn]
  intro t1 t2 heq
  have hidx : (u + t1.1) % C.length = (u + t2.1) % C.length := by
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    exact this
  have hsub : t1.1 = t2.1 := by
    have ht1 : t1.1 < C.length := by omega
    have ht2 : t2.1 < C.length := by omega
    have hmod1 : (u % C.length + t1.1) % C.length = (u % C.length + t2.1) % C.length := by
      simpa [Nat.add_mod] using hidx
    set r := u % C.length
    have hr : r < C.length := Nat.mod_lt _ hL
    by_cases c1 : r + t1.1 < C.length <;> by_cases c2 : r + t2.1 < C.length
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod1; omega
    · have h2 : (r + t2.1) % C.length = r + t2.1 - C.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt c1, h2] at hmod1; omega
    · have h1 : (r + t1.1) % C.length = r + t1.1 - C.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt c2] at hmod1; omega
    · have h1 : (r + t1.1) % C.length = r + t1.1 - C.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (r + t2.1) % C.length = r + t2.1 - C.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hmod1; omega
  exact Fin.ext hsub

lemma cycArcBwd_nodup {V : Type*} {C : List V} (hL : 0 < C.length) (hnd : C.Nodup)
    (u d : ℕ) (hd : d < C.length) :
    (cycArcBwd C hL u d).Nodup := by
  rw [cycArcBwd, List.nodup_ofFn]
  intro t1 t2 heq
  have hidx : (u + (C.length - t1.1 % C.length)) % C.length =
      (u + (C.length - t2.1 % C.length)) % C.length :=
    (List.Nodup.getElem_inj_iff hnd).mp heq
  have ht1 : t1.1 < C.length := by omega
  have ht2 : t2.1 < C.length := by omega
  rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hidx
  have hsub : t1.1 = t2.1 := by
    set L := C.length
    set r := u % L
    have hr : r < L := Nat.mod_lt _ hL
    have h1 : (u + (L - t1.1)) % L = (r + (L - t1.1)) % L := by
      rw [Nat.add_mod, Nat.add_mod r, Nat.mod_mod]
    have h2 : (u + (L - t2.1)) % L = (r + (L - t2.1)) % L := by
      rw [Nat.add_mod, Nat.add_mod r, Nat.mod_mod]
    rw [h1, h2] at hidx
    by_cases c1 : r + (L - t1.1) < L <;> by_cases c2 : r + (L - t2.1) < L
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hidx; omega
    · have m2 : (r + (L - t2.1)) % L = r + (L - t2.1) - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt c1, m2] at hidx; omega
    · have m1 : (r + (L - t1.1)) % L = r + (L - t1.1) - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [m1, Nat.mod_eq_of_lt c2] at hidx; omega
    · have m1 : (r + (L - t1.1)) % L = r + (L - t1.1) - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have m2 : (r + (L - t2.1)) % L = r + (L - t2.1) - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [m1, m2] at hidx; omega
  exact Fin.ext hsub

lemma cycArcFwd_adj {V : Type*} {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    (hL : 0 < C.length) (u d : ℕ) :
    ∀ (i : ℕ) (hi : i + 1 < (cycArcFwd C hL u d).length),
      G.Adj (cycArcFwd C hL u d)[i] (cycArcFwd C hL u d)[i + 1] := by
  intro i hi
  simp only [cycArcFwd, List.getElem_ofFn]
  have h1 : (u + (i + 1)) % C.length = ((u + i) % C.length + 1) % C.length := by
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  exact hC.2.2 ((u + i) % C.length) (Nat.mod_lt _ hL)

lemma cycArcBwd_adj {V : Type*} {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    (hL : 0 < C.length) (u d : ℕ) (hd : d < C.length) :
    ∀ (i : ℕ) (hi : i + 1 < (cycArcBwd C hL u d).length),
      G.Adj (cycArcBwd C hL u d)[i] (cycArcBwd C hL u d)[i + 1] := by
  intro i hi
  simp only [cycArcBwd, List.length_ofFn] at hi
  simp only [cycArcBwd, List.getElem_ofFn]
  have hi0 : i < C.length := by omega
  have hi1 : i + 1 < C.length := by omega
  rw [Nat.mod_eq_of_lt hi0, Nat.mod_eq_of_lt hi1]
  have hstep : (u + (C.length - i)) % C.length =
      ((u + (C.length - (i + 1))) % C.length + 1) % C.length := by
    have heq : u + (C.length - i) = u + (C.length - (i + 1)) + 1 := by omega
    rw [heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hstep]
  exact G.symm (hC.2.2 ((u + (C.length - (i + 1))) % C.length) (Nat.mod_lt _ hL))

lemma cycArcFwd_first {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) (hu : u < C.length) :
    (cycArcFwd C hL u d)[0]'(by simp [cycArcFwd]) = C[u] := by
  simp [cycArcFwd, Nat.mod_eq_of_lt hu]

lemma cycArcFwd_last {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) :
    (cycArcFwd C hL u d)[d]'(by simp [cycArcFwd]) = C[(u + d) % C.length]'(Nat.mod_lt _ hL) := by
  simp [cycArcFwd]

lemma cycArcBwd_first {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) (hu : u < C.length) :
    (cycArcBwd C hL u d)[0]'(by simp [cycArcBwd]) = C[u] := by
  simp [cycArcBwd, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

lemma cycArcBwd_last {V : Type*} (C : List V) (hL : 0 < C.length) (u d : ℕ) (hd : d < C.length) :
    (cycArcBwd C hL u d)[d]'(by simp [cycArcBwd]) =
      C[(u + (C.length - d)) % C.length]'(Nat.mod_lt _ hL) := by
  simp [cycArcBwd, Nat.mod_eq_of_lt hd]

/-- Append two simple paths linked by an edge between the end of `p` and the start of `q`. -/
lemma path_append_adj {V : Type*} {G : SimpleGraph V} {p q : List V}
    (hp_ne : 0 < p.length) (hq_ne : 0 < q.length)
    (hp_adj : ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1])
    (hq_adj : ∀ (i : ℕ) (hi : i + 1 < q.length), G.Adj q[i] q[i + 1])
    (hlink : G.Adj p[p.length - 1] q[0]) :
    ∀ (i : ℕ) (hi : i + 1 < (p ++ q).length), G.Adj (p ++ q)[i] (p ++ q)[i + 1] := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < p.length
  · have h0 : i < p.length := by omega
    rw [List.getElem_append_left h0, List.getElem_append_left h1]
    exact hp_adj i h1
  · by_cases h0 : i < p.length
    · have hi_eq : i = p.length - 1 := by omega
      have hi1_eq : i + 1 - p.length = 0 := by omega
      rw [List.getElem_append_left h0, List.getElem_append_right (by omega)]
      simpa [hi_eq, hi1_eq] using hlink
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - p.length = (i - p.length) + 1 := by omega
      simpa [hidx] using hq_adj (i - p.length) (by omega)

/-- Inductive chain-flattening lemma: flattening a nonempty list of nonempty paths linked
by consecutive bridge edges yields a valid path with the expected first and last vertices. -/
lemma flatten_chain_path {V : Type*} {G : SimpleGraph V} :
    ∀ (segs : List (List V)) (hne : 0 < segs.length),
      (∀ (k : ℕ) (hk : k < segs.length), 0 < segs[k].length) →
      (∀ (k : ℕ) (hk : k < segs.length) (i : ℕ) (hi : i + 1 < segs[k].length),
        G.Adj segs[k][i] segs[k][i + 1]) →
      (∀ (k : ℕ) (hk : k + 1 < segs.length),
        G.Adj (segs[k][segs[k].length - 1]'(by have := ‹∀ (k : ℕ) (hk : k < segs.length), 0 < segs[k].length› k (by omega); omega))
              (segs[k + 1][0]'(‹∀ (k : ℕ) (hk : k < segs.length), 0 < segs[k].length› (k + 1) hk))) →
      ∃ (hfl : 0 < segs.flatten.length),
        (∀ (i : ℕ) (hi : i + 1 < segs.flatten.length), G.Adj segs.flatten[i] segs.flatten[i + 1]) ∧
        segs.flatten[0] = segs[0][0]'(‹∀ (k : ℕ) (hk : k < segs.length), 0 < segs[k].length› 0 hne) ∧
        segs.flatten[segs.flatten.length - 1] =
          segs[segs.length - 1][segs[segs.length - 1].length - 1]'(by
            have := ‹∀ (k : ℕ) (hk : k < segs.length), 0 < segs[k].length› (segs.length - 1) (by omega); omega) := by
  intro segs
  induction segs with
  | nil => intro hne; simp at hne
  | cons s rest ih =>
    intro _ hpos hadj hlink
    cases rest with
    | nil =>
      have hs : 0 < s.length := hpos 0 (by simp)
      refine ⟨by simpa using hs, ?_, by simp, by simp⟩
      intro i hi
      simpa using hadj 0 (by simp) i (by simpa using hi)
    | cons s2 rest2 =>
      have hs : 0 < s.length := hpos 0 (by simp)
      have hpos' : ∀ (k : ℕ) (hk : k < (s2 :: rest2).length), 0 < (s2 :: rest2)[k].length :=
        fun k hk => hpos (k + 1) (by simpa using Nat.succ_lt_succ hk)
      have hadj' : ∀ (k : ℕ) (hk : k < (s2 :: rest2).length) (i : ℕ) (hi : i + 1 < (s2 :: rest2)[k].length),
          G.Adj (s2 :: rest2)[k][i] (s2 :: rest2)[k][i + 1] :=
        fun k hk i hi => hadj (k + 1) (by simpa using Nat.succ_lt_succ hk) i hi
      have hlink' : ∀ (k : ℕ) (hk : k + 1 < (s2 :: rest2).length),
          G.Adj ((s2 :: rest2)[k][(s2 :: rest2)[k].length - 1]'(by have := hpos' k (by omega); omega))
                ((s2 :: rest2)[k + 1][0]'(hpos' (k + 1) hk)) :=
        fun k hk => hlink (k + 1) (by simpa using Nat.succ_lt_succ hk)
      obtain ⟨hfl', hadj_rest, hhead_rest, hlast_rest⟩ := ih (by simp) hpos' hadj' hlink'
      have hlink0 : G.Adj s[s.length - 1] (s2 :: rest2).flatten[0] := by
        rw [hhead_rest]
        exact hlink 0 (by simp)
      have hlen_tot : 0 < (s ++ (s2 :: rest2).flatten).length := by
        rw [List.length_append]; omega
      refine ⟨by simpa using hlen_tot, ?_, ?_, ?_⟩
      · simpa using path_append_adj hs hfl' (hadj 0 (by simp)) hadj_rest hlink0
      · simp only [List.flatten_cons]
        rw [List.getElem_append_left hs]
        rfl
      · simp only [List.flatten_cons]
        have hidx_r : (s ++ (s2 :: rest2).flatten).length - 1 ≥ s.length := by
          rw [List.length_append]; omega
        rw [List.getElem_append_right hidx_r]
        have hsub : (s ++ (s2 :: rest2).flatten).length - 1 - s.length =
            (s2 :: rest2).flatten.length - 1 := by
          rw [List.length_append]; omega
        simpa [hsub] using hlast_rest

/-- Master cycle-gluing lemma: flattening `r ≥ 2` pairwise vertex-disjoint simple paths
linked cyclically by `r` bridge edges yields an `IsSimpleCycle G` of length `∑ (seg t).length`. -/
lemma flatMap_segments_isSimpleCycle {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    (seg : Fin r → List V)
    (hpos : ∀ t : Fin r, 0 < (seg t).length)
    (hnd : ∀ t : Fin r, (seg t).Nodup)
    (hdisj : ∀ t1 t2 : Fin r, t1 ≠ t2 → ∀ v ∈ seg t1, v ∉ seg t2)
    (hadj : ∀ (t : Fin r) (i : ℕ) (hi : i + 1 < (seg t).length), G.Adj (seg t)[i] (seg t)[i + 1])
    (hbridge : ∀ t : Fin r,
      G.Adj ((seg t)[(seg t).length - 1]'(by have := hpos t; omega))
            ((seg ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)[0]'(hpos _)))
    (hlen3 : 3 ≤ ∑ t : Fin r, (seg t).length) :
    IsSimpleCycle G ((List.finRange r).flatMap seg) ∧
      ((List.finRange r).flatMap seg).length = ∑ t : Fin r, (seg t).length := by
  set segs : List (List V) := (List.finRange r).map seg
  have hflat : (List.finRange r).flatMap seg = segs.flatten := by
    rw [List.flatMap_eq_flatten_map]
  have hsegs_len : segs.length = r := by simp [segs]
  have hlen_eq : ((List.finRange r).flatMap seg).length = ∑ t : Fin r, (seg t).length := by
    rw [List.length_flatMap, ← Fin.sum_univ_def]
    simp [Fin.sum_univ_eq_sum_range]
  have hsegs_get : ∀ (k : ℕ) (hk : k < segs.length), segs[k] = seg ⟨k, by omega⟩ := by
    intro k hk
    simp [segs]
  have hsegs_pos : ∀ (k : ℕ) (hk : k < segs.length), 0 < segs[k].length := by
    intro k hk; rw [hsegs_get k hk]; exact hpos _
  have hsegs_adj : ∀ (k : ℕ) (hk : k < segs.length) (i : ℕ) (hi : i + 1 < segs[k].length),
      G.Adj segs[k][i] segs[k][i + 1] := by
    intro k hk i hi
    have hEq := hsegs_get k hk
    have hi' : i + 1 < (seg ⟨k, by omega⟩).length := by simpa [hEq] using hi
    simpa [hEq] using hadj ⟨k, by omega⟩ i hi'
  have hsegs_link : ∀ (k : ℕ) (hk : k + 1 < segs.length),
      G.Adj (segs[k][segs[k].length - 1]'(by have := hsegs_pos k (by omega); omega))
            (segs[k + 1][0]'(hsegs_pos (k + 1) hk)) := by
    intro k hk
    have hk_lt : k + 1 < r := by omega
    have hEq1 := hsegs_get k (by omega)
    have hEq2 := hsegs_get (k + 1) hk
    have hmod : (k + 1) % r = k + 1 := Nat.mod_eq_of_lt hk_lt
    have hb := hbridge ⟨k, by omega⟩
    simpa [hEq1, hEq2, hmod] using hb
  obtain ⟨hfl_pos, hfl_adj, hfl_head, hfl_last⟩ :=
    flatten_chain_path segs (by omega) hsegs_pos hsegs_adj hsegs_link
  have hwrap : G.Adj (segs.flatten[segs.flatten.length - 1]'(by omega))
      (segs.flatten[0]'hfl_pos) := by
    rw [hfl_last, hfl_head]
    have hEqLast := hsegs_get (segs.length - 1) (by omega)
    have hEqZero := hsegs_get 0 (by omega)
    have hb := hbridge ⟨r - 1, by omega⟩
    have hmod : (r - 1 + 1) % r = 0 := by
      have : r - 1 + 1 = r := by omega
      rw [this, Nat.mod_self]
    have hlen_sub : segs.length - 1 = r - 1 := by omega
    simpa [hEqLast, hEqZero, hmod, hlen_sub] using hb
  have hnodup : ((List.finRange r).flatMap seg).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => hnd t, ?_⟩
    exact (List.nodup_finRange r).imp_of_mem fun {t1 t2} _ _ hne =>
      List.disjoint_iff_ne.mpr fun v hv1 w hv2 heq => hdisj t1 t2 hne v hv1 (heq ▸ hv2)
  refine ⟨?_, hlen_eq⟩
  rw [hflat]
  exact isSimpleCycle_of_path_and_wrap (by rw [← hflat, hlen_eq]; exact hlen3)
    (by rw [← hflat]; exact hnodup) hfl_adj hwrap

/-! ### Section 3: Single-Cycle Chord-Switch & Crossing-Chords K₄ Spectrum -/

/-- **Theorem 3 (1-Chord Switch Sum Identity)**:
A simple cycle `C` of length `L ≥ 4` with a chord between indices `i < j`
(`2 ≤ j - i ≤ L - 2`) yields 2 explicit simple cycles of lengths `a + 1` and `b + 1`
(where `a = j - i`, `b = L - a`) satisfying `(a + 1) + (b + 1) = L + 2`. -/
theorem chord_switch_two_cycles_sum_identity {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsSimpleCycle G C)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < C.length) (hgap : j - i + 2 ≤ C.length)
    (hchord : G.Adj C[i] C[j]) :
    HasCycleLen G (j - i + 1) ∧
    HasCycleLen G (C.length - (j - i) + 1) ∧
    (j - i + 1) + (C.length - (j - i) + 1) = C.length + 2 := by
  have hL : 0 < C.length := by have := hC.1; omega
  set a := j - i
  set b := C.length - a
  have ha_lt : a < C.length := by omega
  have hb_lt : b < C.length := by omega
  have hcyc1 : HasCycleLen G (a + 1) := by
    refine ⟨cycArcFwd C hL i a, ?_, cycArcFwd_length C hL i a⟩
    refine isSimpleCycle_of_path_and_wrap (by rw [cycArcFwd_length]; omega)
      (cycArcFwd_nodup hL hC.2.1 i a ha_lt) (cycArcFwd_adj hC hL i a) ?_
    have hlast : (cycArcFwd C hL i a)[(cycArcFwd C hL i a).length - 1]'(by rw [cycArcFwd_length]; omega) = C[j] := by
      have h1 : (cycArcFwd C hL i a).length - 1 = a := by rw [cycArcFwd_length]; omega
      simp only [h1, cycArcFwd_last]
      have h2 : (i + a) % C.length = j := by rw [show i + a = j by omega, Nat.mod_eq_of_lt hj]
      simp [h2]
    have hfirst : (cycArcFwd C hL i a)[0]'(by rw [cycArcFwd_length]; omega) = C[i] :=
      cycArcFwd_first C hL i a (by omega)
    rw [hlast, hfirst]
    exact G.symm hchord
  have hcyc2 : HasCycleLen G (b + 1) := by
    refine ⟨cycArcBwd C hL i b, ?_, cycArcBwd_length C hL i b⟩
    refine isSimpleCycle_of_path_and_wrap (by rw [cycArcBwd_length]; omega)
      (cycArcBwd_nodup hL hC.2.1 i b hb_lt) (cycArcBwd_adj hC hL i b hb_lt) ?_
    have hlast : (cycArcBwd C hL i b)[(cycArcBwd C hL i b).length - 1]'(by rw [cycArcBwd_length]; omega) = C[j] := by
      have h1 : (cycArcBwd C hL i b).length - 1 = b := by rw [cycArcBwd_length]; omega
      simp only [h1, cycArcBwd_last C hL i b hb_lt]
      have h2 : (i + (C.length - b)) % C.length = j := by
        rw [show i + (C.length - b) = j by omega, Nat.mod_eq_of_lt hj]
      simp [h2]
    have hfirst : (cycArcBwd C hL i b)[0]'(by rw [cycArcBwd_length]; omega) = C[i] :=
      cycArcBwd_first C hL i b (by omega)
    rw [hlast, hfirst]
    exact G.symm hchord
  exact ⟨hcyc1, hcyc2, by omega⟩

/-- Helper: two disjoint forward arcs on a single cycle `C` linked by two crossing chords form a simple cycle. -/
lemma two_arc_cycle_on_single_cycle {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsSimpleCycle G C)
    {p0 p1 p2 p3 : ℕ} (hp01 : p0 < p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp3L : p3 < C.length)
    (hch1 : G.Adj C[p0] C[p2]) (hch2 : G.Adj C[p1] C[p3]) :
    HasCycleLen G ((p1 - p0) + (p3 - p2) + 2) := by
  have hL : 0 < C.length := by have := hC.1; omega
  set d1 := p1 - p0
  set d2 := p3 - p2
  set seg : Fin 2 → List V := fun t =>
    if t.1 = 0 then cycArcFwd C hL p0 d1 else cycArcFwd C hL p3 (C.length - p3 + p2 - C.length)
  -- Actually simpler: seg 0 = forward from p0 to p1 (len d1+1), seg 1 = backward from p3 to p2 (len d2+1)!
  set seg' : Fin 2 → List V := fun t =>
    if t.1 = 0 then cycArcFwd C hL p0 d1 else cycArcBwd C hL p3 d2
  have hpos : ∀ t : Fin 2, 0 < (seg' t).length := by
    intro t; fin_cases t <;> simp [seg', cycArcFwd_length, cycArcBwd_length]
  have hnd : ∀ t : Fin 2, (seg' t).Nodup := by
    intro t; fin_cases t
    · simpa [seg'] using cycArcFwd_nodup hL hC.2.1 p0 d1 (by omega)
    · simpa [seg'] using cycArcBwd_nodup hL hC.2.1 p3 d2 (by omega)
  have hdisj : ∀ t1 t2 : Fin 2, t1 ≠ t2 → ∀ v ∈ seg' t1, v ∉ seg' t2 := by
    have h01 : ∀ v ∈ cycArcFwd C hL p0 d1, v ∉ cycArcBwd C hL p3 d2 := by
      intro v hv1 hv2
      simp only [cycArcFwd, cycArcBwd, List.mem_ofFn] at hv1 hv2
      obtain ⟨k1, hk1⟩ := hv1
      obtain ⟨k2, hk2⟩ := hv2
      have heq : C[(p0 + k1.1) % C.length]'(Nat.mod_lt _ hL) =
          C[(p3 + (C.length - k2.1 % C.length)) % C.length]'(Nat.mod_lt _ hL) :=
        hk1.trans hk2.symm
      have hidx := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
      have h1 : (p0 + k1.1) % C.length = p0 + k1.1 := Nat.mod_eq_of_lt (by omega)
      have hk2_lt : k2.1 < C.length := by omega
      rw [Nat.mod_eq_of_lt hk2_lt] at hidx
      have h2 : (p3 + (C.length - k2.1)) % C.length = p3 - k2.1 := by
        have : p3 + (C.length - k2.1) = (p3 - k2.1) + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hidx
      omega
    intro t1 t2 hne v hv1 hv2
    fin_cases t1 <;> fin_cases t2
    · exact hne rfl
    · exact h01 v (by simpa [seg'] using hv1) (by simpa [seg'] using hv2)
    · exact h01 v (by simpa [seg'] using hv2) (by simpa [seg'] using hv1)
    · exact hne rfl
  have hadj : ∀ (t : Fin 2) (i : ℕ) (hi : i + 1 < (seg' t).length),
      G.Adj (seg' t)[i] (seg' t)[i + 1] := by
    intro t i hi; fin_cases t
    · exact cycArcFwd_adj hC hL p0 d1 i hi
    · exact cycArcBwd_adj hC hL p3 d2 (by omega) i hi
  have hbridge : ∀ t : Fin 2,
      G.Adj ((seg' t)[(seg' t).length - 1]'(by have := hpos t; omega))
            ((seg' ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩)[0]'(hpos _)) := by
    intro t; fin_cases t
    · -- End of seg' 0 is C[p1], start of seg' 1 is C[p3]
      simp only [seg', Fin.zero_eta, Fin.isValue, ite_true]
      have hlast : (cycArcFwd C hL p0 d1)[(cycArcFwd C hL p0 d1).length - 1]'(by rw [cycArcFwd_length]; omega) = C[p1] := by
        have h1 : (cycArcFwd C hL p0 d1).length - 1 = d1 := by rw [cycArcFwd_length]; omega
        simp only [h1, cycArcFwd_last]
        have h2 : (p0 + d1) % C.length = p1 := by rw [show p0 + d1 = p1 by omega, Nat.mod_eq_of_lt (by omega)]
        simp [h2]
      have hfirst : (cycArcBwd C hL p3 d2)[0]'(by rw [cycArcBwd_length]; omega) = C[p3] :=
        cycArcBwd_first C hL p3 d2 hp3L
      simpa [hlast, hfirst] using hch2
    · -- End of seg' 1 is C[p2], start of seg' 0 is C[p0]
      simp only [seg', Fin.mk_one, Fin.isValue, Nat.one_ne_zero, ite_false]
      have hlast : (cycArcBwd C hL p3 d2)[(cycArcBwd C hL p3 d2).length - 1]'(by rw [cycArcBwd_length]; omega) = C[p2] := by
        have h1 : (cycArcBwd C hL p3 d2).length - 1 = d2 := by rw [cycArcBwd_length]; omega
        simp only [h1, cycArcBwd_last C hL p3 d2 (by omega)]
        have h2 : (p3 + (C.length - d2)) % C.length = p2 := by
          have : p3 + (C.length - d2) = p2 + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [h2]
      have hfirst : (cycArcFwd C hL p0 d1)[0]'(by rw [cycArcFwd_length]; omega) = C[p0] :=
        cycArcFwd_first C hL p0 d1 (by omega)
      simpa [hlast, hfirst] using G.symm hch1
  have hsum : ∑ t : Fin 2, (seg' t).length = d1 + d2 + 2 := by
    rw [Fin.sum_univ_two]
    simp [seg', cycArcFwd_length, cycArcBwd_length]
    omega
  obtain ⟨hcyc, hlen⟩ := flatMap_segments_isSimpleCycle (by omega) seg' hpos hnd hdisj hadj hbridge (by omega)
  exact ⟨_, hcyc, by rw [hlen, hsum]⟩

/-- **Theorem 4 (Crossing 2-Chord K₄-Subdivision 7-Cycle Spectrum)**:
Two crossing chords `(C[p0], C[p2])` and `(C[p1], C[p3])` on a simple cycle `C` of length `L`
partition `C` into 4 arcs `a₁ = p1 - p0`, `a₂ = p2 - p1`, `a₃ = p3 - p2`, `a₄ = L - (p3 - p0)`
and produce **7 explicit simple cycles** in `G` satisfying the 3 exact sum-conservation laws
(`L + 2`, `L + 2`, `L + 4`). -/
theorem crossing_chords_k4_seven_cycles {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsSimpleCycle G C)
    {p0 p1 p2 p3 : ℕ} (hp01 : p0 < p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp3L : p3 < C.length)
    (hch1 : G.Adj C[p0] C[p2]) (hch2 : G.Adj C[p1] C[p3]) :
    let a1 := p1 - p0
    let a2 := p2 - p1
    let a3 := p3 - p2
    let a4 := C.length - (p3 - p0)
    HasCycleLen G C.length ∧
    HasCycleLen G (a1 + a2 + 1) ∧
    HasCycleLen G (a3 + a4 + 1) ∧
    HasCycleLen G (a2 + a3 + 1) ∧
    HasCycleLen G (a4 + a1 + 1) ∧
    HasCycleLen G (a1 + a3 + 2) ∧
    HasCycleLen G (a2 + a4 + 2) ∧
    (a1 + a2 + 1) + (a3 + a4 + 1) = C.length + 2 ∧
    (a2 + a3 + 1) + (a4 + a1 + 1) = C.length + 2 ∧
    (a1 + a3 + 2) + (a2 + a4 + 2) = C.length + 4 := by
  intro a1 a2 a3 a4
  have h1 := chord_switch_two_cycles_sum_identity hC (i := p0) (j := p2) (by omega) (by omega) (by omega) hch1
  have h2 := chord_switch_two_cycles_sum_identity hC (i := p1) (j := p3) (by omega) (by omega) (by omega) hch2
  have hcross1 := two_arc_cycle_on_single_cycle hC hp01 hp12 hp23 hp3L hch1 hch2
  -- Second crossing cycle a2 + a4 + 2: seg 0 = forward from p1 to p2 (len a2+1), seg 1 = backward from p0 to p3 (len a4+1)
  have hL : 0 < C.length := by have := hC.1; omega
  have hcross2 : HasCycleLen G (a2 + a4 + 2) := by
    set seg2 : Fin 2 → List V := fun t =>
      if t.1 = 0 then cycArcFwd C hL p1 a2 else cycArcBwd C hL p0 a4
    have hpos : ∀ t : Fin 2, 0 < (seg2 t).length := by
      intro t; fin_cases t <;> simp [seg2, cycArcFwd_length, cycArcBwd_length]
    have hnd : ∀ t : Fin 2, (seg2 t).Nodup := by
      intro t; fin_cases t
      · simpa [seg2] using cycArcFwd_nodup hL hC.2.1 p1 a2 (by omega)
      · simpa [seg2] using cycArcBwd_nodup hL hC.2.1 p0 a4 (by omega)
    have hdisj : ∀ t1 t2 : Fin 2, t1 ≠ t2 → ∀ v ∈ seg2 t1, v ∉ seg2 t2 := by
      have h01 : ∀ v ∈ cycArcFwd C hL p1 a2, v ∉ cycArcBwd C hL p0 a4 := by
        intro v hv1 hv2
        simp only [cycArcFwd, cycArcBwd, List.mem_ofFn] at hv1 hv2
        obtain ⟨k1, hk1⟩ := hv1
        obtain ⟨k2, hk2⟩ := hv2
        have heq : C[(p1 + k1.1) % C.length]'(Nat.mod_lt _ hL) =
            C[(p0 + (C.length - k2.1 % C.length)) % C.length]'(Nat.mod_lt _ hL) :=
          hk1.trans hk2.symm
        have hidx := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
        have h1' : (p1 + k1.1) % C.length = p1 + k1.1 := Nat.mod_eq_of_lt (by omega)
        have hk2_lt : k2.1 < C.length := by omega
        rw [Nat.mod_eq_of_lt hk2_lt] at hidx
        by_cases hle : k2.1 ≤ p0
        · have h2' : (p0 + (C.length - k2.1)) % C.length = p0 - k2.1 := by
            have : p0 + (C.length - k2.1) = (p0 - k2.1) + C.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1', h2'] at hidx; omega
        · have h2' : (p0 + (C.length - k2.1)) % C.length = p0 + C.length - k2.1 := by
            rw [show p0 + (C.length - k2.1) = p0 + C.length - k2.1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1', h2'] at hidx; omega
      intro t1 t2 hne v hv1 hv2
      fin_cases t1 <;> fin_cases t2
      · exact hne rfl
      · exact h01 v (by simpa [seg2] using hv1) (by simpa [seg2] using hv2)
      · exact h01 v (by simpa [seg2] using hv2) (by simpa [seg2] using hv1)
      · exact hne rfl
    have hadj : ∀ (t : Fin 2) (i : ℕ) (hi : i + 1 < (seg2 t).length),
        G.Adj (seg2 t)[i] (seg2 t)[i + 1] := by
      intro t i hi; fin_cases t
      · exact cycArcFwd_adj hC hL p1 a2 i hi
      · exact cycArcBwd_adj hC hL p0 a4 (by omega) i hi
    have hbridge : ∀ t : Fin 2,
        G.Adj ((seg2 t)[(seg2 t).length - 1]'(by have := hpos t; omega))
              ((seg2 ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩)[0]'(hpos _)) := by
      intro t; fin_cases t
      · simp only [seg2, Fin.zero_eta, Fin.isValue, ite_true]
        have hlast : (cycArcFwd C hL p1 a2)[(cycArcFwd C hL p1 a2).length - 1]'(by rw [cycArcFwd_length]; omega) = C[p2] := by
          have hl1 : (cycArcFwd C hL p1 a2).length - 1 = a2 := by rw [cycArcFwd_length]; omega
          simp only [hl1, cycArcFwd_last]
          have hl2 : (p1 + a2) % C.length = p2 := by rw [show p1 + a2 = p2 by omega, Nat.mod_eq_of_lt (by omega)]
          simp [hl2]
        have hfirst : (cycArcBwd C hL p0 a4)[0]'(by rw [cycArcBwd_length]; omega) = C[p0] :=
          cycArcBwd_first C hL p0 a4 (by omega)
        simpa [hlast, hfirst] using G.symm hch1
      · simp only [seg2, Fin.mk_one, Fin.isValue, Nat.one_ne_zero, ite_false]
        have hlast : (cycArcBwd C hL p0 a4)[(cycArcBwd C hL p0 a4).length - 1]'(by rw [cycArcBwd_length]; omega) = C[p3] := by
          have hl1 : (cycArcBwd C hL p0 a4).length - 1 = a4 := by rw [cycArcBwd_length]; omega
          simp only [hl1, cycArcBwd_last C hL p0 a4 (by omega)]
          have hl2 : (p0 + (C.length - a4)) % C.length = p3 := by
            rw [show p0 + (C.length - a4) = p3 by omega, Nat.mod_eq_of_lt hp3L]
          simp [hl2]
        have hfirst : (cycArcFwd C hL p1 a2)[0]'(by rw [cycArcFwd_length]; omega) = C[p1] :=
          cycArcFwd_first C hL p1 a2 (by omega)
        simpa [hlast, hfirst] using G.symm hch2
    have hsum : ∑ t : Fin 2, (seg2 t).length = a2 + a4 + 2 := by
      rw [Fin.sum_univ_two]
      simp [seg2, cycArcFwd_length, cycArcBwd_length]
      omega
    obtain ⟨hcyc, hlen⟩ := flatMap_segments_isSimpleCycle (by omega) seg2 hpos hnd hdisj hadj hbridge (by omega)
    exact ⟨_, hcyc, by rw [hlen, hsum]⟩
  refine ⟨⟨C, hC, rfl⟩, ?_, ?_, ?_, ?_, hcross1, hcross2, by omega, by omega, by omega⟩
  · simpa [show p2 - p0 = a1 + a2 by omega] using h1.1
  · simpa [show C.length - (p2 - p0) = a3 + a4 by omega] using h1.2.1
  · simpa [show p3 - p1 = a2 + a3 by omega] using h2.1
  · simpa [show C.length - (p3 - p1) = a4 + a1 by omega] using h2.2.1

/-! ### Section 4: Quotient r-Cycle MultiSlotChain in G / F & 2-Cycle Bridge-Pair Spectra -/

/-- A simple `r`-cycle `Γ` in the contracted 2-factor multigraph `G / F` (`r ≥ 2`):
`r` pairwise vertex-disjoint simple cycles `C_0, ..., C_{r-1}` linked cyclically by `r`
matching cross-edges `(C_t[w_t], C_{t+1}[u_{t+1}])` with `u_t ≠ w_t` on every cycle. -/
structure QuotientCycle {V : Type*} (G : SimpleGraph V) (r : ℕ) where
  hr : 2 ≤ r
  cyc : Fin r → List V
  hcyc : ∀ t : Fin r, IsSimpleCycle G (cyc t)
  hdisj : ∀ t1 t2 : Fin r, t1 ≠ t2 → ∀ v ∈ cyc t1, v ∉ cyc t2
  u : Fin r → ℕ
  w : Fin r → ℕ
  hu : ∀ t : Fin r, u t < (cyc t).length
  hw : ∀ t : Fin r, w t < (cyc t).length
  hne : ∀ t : Fin r, u t ≠ w t
  hbridge : ∀ t : Fin r,
    G.Adj ((cyc t)[w t]'(hw t))
          ((cyc ⟨(t.1 + 1) % r, Nat.mod_lt _ (by have := hr; omega)⟩)[u ⟨(t.1 + 1) % r, Nat.mod_lt _ (by have := hr; omega)⟩]'(hu _))

/-- Forward arc edge-length from `u t` to `w t` on cycle `t`. -/
def QuotientCycle.fwdDist {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) (t : Fin r) : ℕ :=
  (Γ.w t + (Γ.cyc t).length - Γ.u t) % (Γ.cyc t).length

/-- Backward arc edge-length from `u t` to `w t` on cycle `t`. -/
def QuotientCycle.bwdDist {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) (t : Fin r) : ℕ :=
  (Γ.cyc t).length - Γ.fwdDist t

/-- Shorter arc edge-length `a_t = min(fwdDist t, bwdDist t)` on cycle `t`. -/
def QuotientCycle.shortArc {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) (t : Fin r) : ℕ :=
  min (Γ.fwdDist t) (Γ.bwdDist t)

/-- Longer arc edge-length `b_t = max(fwdDist t, bwdDist t)` on cycle `t`. -/
def QuotientCycle.longArc {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) (t : Fin r) : ℕ :=
  max (Γ.fwdDist t) (Γ.bwdDist t)

/-- Slot delta `Δ_t = b_t - a_t = |C_t| - 2 a_t` on cycle `t`. -/
def QuotientCycle.slotDelta {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) (t : Fin r) : ℕ :=
  Γ.longArc t - Γ.shortArc t

/-- Base length `B_0 = r + ∑ a_t` of the quotient-cycle `MultiSlotChain`. -/
def QuotientCycle.baseLen {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) : ℕ :=
  r + ∑ t : Fin r, Γ.shortArc t

/-- Maximum length `B_max = r + ∑ b_t` of the quotient-cycle `MultiSlotChain`. -/
def QuotientCycle.maxLen {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) : ℕ :=
  r + ∑ t : Fin r, Γ.longArc t

lemma QuotientCycle.fwdDist_pos_lt {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r) (t : Fin r) :
    0 < Γ.fwdDist t ∧ Γ.fwdDist t < (Γ.cyc t).length := by
  have hL : 0 < (Γ.cyc t).length := by have := (Γ.hcyc t).1; omega
  have hu := Γ.hu t
  have hw := Γ.hw t
  have hne := Γ.hne t
  refine ⟨?_, Nat.mod_lt _ hL⟩
  unfold QuotientCycle.fwdDist
  by_cases hle : Γ.u t ≤ Γ.w t
  · have : Γ.w t + (Γ.cyc t).length - Γ.u t = (Γ.w t - Γ.u t) + (Γ.cyc t).length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma QuotientCycle.bwdDist_pos_lt {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r) (t : Fin r) :
    0 < Γ.bwdDist t ∧ Γ.bwdDist t < (Γ.cyc t).length := by
  have ⟨h1, h2⟩ := Γ.fwdDist_pos_lt t
  unfold QuotientCycle.bwdDist
  omega

lemma QuotientCycle.short_add_long {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r) (t : Fin r) :
    Γ.shortArc t + Γ.longArc t = (Γ.cyc t).length := by
  have ⟨_, h2⟩ := Γ.fwdDist_pos_lt t
  unfold QuotientCycle.shortArc QuotientCycle.longArc QuotientCycle.bwdDist
  omega

lemma QuotientCycle.slotDelta_eq {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r) (t : Fin r) :
    Γ.slotDelta t = (Γ.cyc t).length - 2 * Γ.shortArc t := by
  have h := Γ.short_add_long t
  unfold QuotientCycle.slotDelta QuotientCycle.shortArc QuotientCycle.longArc at *
  omega

lemma QuotientCycle.maxLen_eq {V : Type*} {G : SimpleGraph V} {r : ℕ} (Γ : QuotientCycle G r) :
    Γ.maxLen = Γ.baseLen + ∑ t : Fin r, Γ.slotDelta t := by
  unfold QuotientCycle.maxLen QuotientCycle.baseLen
  rw [Nat.add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  unfold QuotientCycle.slotDelta QuotientCycle.shortArc QuotientCycle.longArc
  omega

/-- **Theorem 8 (Crown Jewel — Quotient `r`-Cycle Matching `MultiSlotChain`)**:
For ANY simple `r`-cycle `Γ` (`r ≥ 2`) in the contracted 2-factor multigraph `G / F`
and ANY subset `S : Finset (Fin r)` (all `2^r` binary choices!), `G` contains an explicit
simple cycle of length `Γ.baseLen + ∑ t ∈ S, Γ.slotDelta t`. -/
theorem quotient_cycle_matching_multislot {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r) (S : Finset (Fin r)) :
    HasCycleLen G (Γ.baseLen + ∑ t ∈ S, Γ.slotDelta t) := by
  -- For each t : Fin r, choose either forward or backward arc to match shortArc (if t ∉ S) or longArc (if t ∈ S)
  let useFwd : Fin r → Bool := fun t =>
    if t ∈ S then decide (Γ.bwdDist t ≤ Γ.fwdDist t) else decide (Γ.fwdDist t ≤ Γ.bwdDist t)
  let seg : Fin r → List V := fun t =>
    have hL : 0 < (Γ.cyc t).length := by have := (Γ.hcyc t).1; omega
    if useFwd t then cycArcFwd (Γ.cyc t) hL (Γ.u t) (Γ.fwdDist t)
    else cycArcBwd (Γ.cyc t) hL (Γ.u t) (Γ.bwdDist t)
  have hseg_len : ∀ t : Fin r,
      (seg t).length = Γ.shortArc t + 1 + (if t ∈ S then Γ.slotDelta t else 0) := by
    intro t
    have hf := Γ.fwdDist_pos_lt t
    have hb := Γ.bwdDist_pos_lt t
    by_cases ht : t ∈ S
    · by_cases hcmp : Γ.bwdDist t ≤ Γ.fwdDist t
      · simp only [seg, useFwd, ht, ite_true, decide_eq_true_eq, hcmp, cycArcFwd_length,
          QuotientCycle.shortArc, QuotientCycle.longArc, QuotientCycle.slotDelta]
        omega
      · simp only [seg, useFwd, ht, ite_true, decide_eq_true_eq, hcmp, ite_false, cycArcBwd_length,
          QuotientCycle.shortArc, QuotientCycle.longArc, QuotientCycle.slotDelta]
        omega
    · by_cases hcmp : Γ.fwdDist t ≤ Γ.bwdDist t
      · simp only [seg, useFwd, ht, ite_false, decide_eq_true_eq, hcmp, ite_true, cycArcFwd_length,
          QuotientCycle.shortArc]
        omega
      · simp only [seg, useFwd, ht, ite_false, decide_eq_true_eq, hcmp, cycArcBwd_length,
          QuotientCycle.shortArc]
        omega
  have hpos : ∀ t : Fin r, 0 < (seg t).length := by
    intro t; rw [hseg_len t]; omega
  have hnd : ∀ t : Fin r, (seg t).Nodup := by
    intro t
    have hL : 0 < (Γ.cyc t).length := by have := (Γ.hcyc t).1; omega
    simp only [seg]
    split_ifs
    · exact cycArcFwd_nodup hL (Γ.hcyc t).2.1 (Γ.u t) (Γ.fwdDist t) (Γ.fwdDist_pos_lt t).2
    · exact cycArcBwd_nodup hL (Γ.hcyc t).2.1 (Γ.u t) (Γ.bwdDist t) (Γ.bwdDist_pos_lt t).2
  have hdisj : ∀ t1 t2 : Fin r, t1 ≠ t2 → ∀ v ∈ seg t1, v ∉ seg t2 := by
    intro t1 t2 hne v hv1 hv2
    have hmem1 : v ∈ Γ.cyc t1 := by
      simp only [seg] at hv1
      split_ifs at hv1
      · exact cycArcFwd_mem _ _ _ hv1
      · exact cycArcBwd_mem _ _ _ hv1
    have hmem2 : v ∈ Γ.cyc t2 := by
      simp only [seg] at hv2
      split_ifs at hv2
      · exact cycArcFwd_mem _ _ _ hv2
      · exact cycArcBwd_mem _ _ _ hv2
    exact Γ.hdisj t1 t2 hne v hmem1 hmem2
  have hadj : ∀ (t : Fin r) (i : ℕ) (hi : i + 1 < (seg t).length),
      G.Adj (seg t)[i] (seg t)[i + 1] := by
    intro t i hi
    simp only [seg] at hi ⊢
    split_ifs with hcond
    · simp only [hcond, ite_true] at hi
      exact cycArcFwd_adj (Γ.hcyc t) _ _ _ i hi
    · simp only [hcond, ite_false] at hi
      exact cycArcBwd_adj (Γ.hcyc t) _ _ _ (Γ.bwdDist_pos_lt t).2 i hi
  have hfirst : ∀ t : Fin r, (seg t)[0]'(hpos t) = (Γ.cyc t)[Γ.u t]'(Γ.hu t) := by
    intro t
    simp only [seg]
    split_ifs
    · exact cycArcFwd_first (Γ.cyc t) _ (Γ.u t) (Γ.fwdDist t) (Γ.hu t)
    · exact cycArcBwd_first (Γ.cyc t) _ (Γ.u t) (Γ.bwdDist t) (Γ.hu t)
  have hlast : ∀ t : Fin r, (seg t)[(seg t).length - 1]'(by have := hpos t; omega) =
      (Γ.cyc t)[Γ.w t]'(Γ.hw t) := by
    intro t
    have hL : 0 < (Γ.cyc t).length := by have := (Γ.hcyc t).1; omega
    have hu := Γ.hu t
    have hw := Γ.hw t
    have hne := Γ.hne t
    have hfwd_eq : (Γ.u t + Γ.fwdDist t) % (Γ.cyc t).length = Γ.w t := by
      unfold QuotientCycle.fwdDist
      by_cases hle : Γ.u t ≤ Γ.w t
      · have h1 : (Γ.w t + (Γ.cyc t).length - Γ.u t) % (Γ.cyc t).length = Γ.w t - Γ.u t := by
          have : Γ.w t + (Γ.cyc t).length - Γ.u t = (Γ.w t - Γ.u t) + (Γ.cyc t).length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show Γ.u t + (Γ.w t - Γ.u t) = Γ.w t by omega, Nat.mod_eq_of_lt hw]
      · have h1 : (Γ.w t + (Γ.cyc t).length - Γ.u t) % (Γ.cyc t).length =
            Γ.w t + (Γ.cyc t).length - Γ.u t := Nat.mod_eq_of_lt (by omega)
        rw [h1, show Γ.u t + (Γ.w t + (Γ.cyc t).length - Γ.u t) = Γ.w t + (Γ.cyc t).length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hw]
    simp only [seg]
    split_ifs with hcond
    · have hl : (cycArcFwd (Γ.cyc t) hL (Γ.u t) (Γ.fwdDist t)).length - 1 = Γ.fwdDist t := by
        rw [cycArcFwd_length]; omega
      simp only [hl, cycArcFwd_last, hfwd_eq]
    · have hb_lt := (Γ.bwdDist_pos_lt t).2
      have hl : (cycArcBwd (Γ.cyc t) hL (Γ.u t) (Γ.bwdDist t)).length - 1 = Γ.bwdDist t := by
        rw [cycArcBwd_length]; omega
      simp only [hl, cycArcBwd_last (Γ.cyc t) hL (Γ.u t) (Γ.bwdDist t) hb_lt]
      have hsub : (Γ.cyc t).length - Γ.bwdDist t = Γ.fwdDist t := by
        have := (Γ.fwdDist_pos_lt t).2
        unfold QuotientCycle.bwdDist; omega
      simp [hsub, hfwd_eq]
  have hbridge : ∀ t : Fin r,
      G.Adj ((seg t)[(seg t).length - 1]'(by have := hpos t; omega))
            ((seg ⟨(t.1 + 1) % r, Nat.mod_lt _ (by have := Γ.hr; omega)⟩)[0]'(hpos _)) := by
    intro t
    rw [hlast t, hfirst]
    exact Γ.hbridge t
  have hsum : ∑ t : Fin r, (seg t).length = Γ.baseLen + ∑ t ∈ S, Γ.slotDelta t := by
    calc ∑ t : Fin r, (seg t).length
        = ∑ t : Fin r, (Γ.shortArc t + 1 + (if t ∈ S then Γ.slotDelta t else 0)) :=
          Finset.sum_congr rfl (fun t _ => hseg_len t)
      _ = (∑ t : Fin r, (Γ.shortArc t + 1)) + ∑ t : Fin r, (if t ∈ S then Γ.slotDelta t else 0) :=
          Finset.sum_add_distrib
      _ = (∑ t : Fin r, Γ.shortArc t + ∑ _t : Fin r, (1 : ℕ)) + ∑ t ∈ S, Γ.slotDelta t := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      _ = Γ.baseLen + ∑ t ∈ S, Γ.slotDelta t := by
          simp [QuotientCycle.baseLen, Nat.add_comm]
  have hlen3 : 3 ≤ ∑ t : Fin r, (seg t).length := by
    rw [hsum]
    have hge : r ≤ ∑ t : Fin r, Γ.shortArc t := by
      calc r = ∑ _t : Fin r, (1 : ℕ) := by simp
        _ ≤ ∑ t : Fin r, Γ.shortArc t := Finset.sum_le_sum fun t _ => by
            have := (Γ.fwdDist_pos_lt t).1
            have := (Γ.bwdDist_pos_lt t).1
            unfold QuotientCycle.shortArc; omega
    have := Γ.hr
    unfold QuotientCycle.baseLen
    omega
  obtain ⟨hcyc, hlen⟩ := flatMap_segments_isSimpleCycle Γ.hr seg hpos hnd hdisj hadj hbridge hlen3
  exact ⟨_, hcyc, by rw [hlen, hsum]⟩

/-- **Theorem 5 (2-Cycle Bridge-Pair 4-Way Spectrum & Sum-Pairing Identity)**:
Two vertex-disjoint simple cycles `C_1, C_2` joined by 2 vertex-disjoint matching cross-edges
yield 4 explicit simple merged cycles of lengths `a₁+a₂+2, a₁+b₂+2, b₁+a₂+2, b₁+b₂+2`
satisfying the exact sum-pairing identity `(a₁+a₂+2)+(b₁+b₂+2) = L₁+L₂+4`. -/
theorem two_cycle_bridge_pair_four_spectrum {V : Type*} {G : SimpleGraph V}
    {C1 C2 : List V} (hC1 : IsSimpleCycle G C1) (hC2 : IsSimpleCycle G C2)
    (hdisj : ∀ v ∈ C1, v ∉ C2)
    {i1 i2 j1 j2 : ℕ} (hi1 : i1 < i2) (hi2 : i2 < C1.length)
    (hj1 : j1 < j2) (hj2 : j2 < C2.length)
    (he1 : G.Adj C1[i1] C2[j1]) (he2 : G.Adj C1[i2] C2[j2]) :
    let a1 := i2 - i1
    let b1 := C1.length - a1
    let a2 := j2 - j1
    let b2 := C2.length - a2
    HasCycleLen G (a1 + a2 + 2) ∧
    HasCycleLen G (a1 + b2 + 2) ∧
    HasCycleLen G (b1 + a2 + 2) ∧
    HasCycleLen G (b1 + b2 + 2) ∧
    (a1 + a2 + 2) + (b1 + b2 + 2) = C1.length + C2.length + 4 ∧
    (a1 + b2 + 2) + (b1 + a2 + 2) = C1.length + C2.length + 4 := by
  intro a1 b1 a2 b2
  let Γ : QuotientCycle G 2 := {
    hr := le_rfl
    cyc := fun t => if t.1 = 0 then C1 else C2
    hcyc := fun t => by fin_cases t <;> assumption
    hdisj := fun t1 t2 hne v hv1 hv2 => by
      fin_cases t1 <;> fin_cases t2
      · exact hne rfl
      · exact hdisj v hv1 hv2
      · exact hdisj v hv2 hv1
      · exact hne rfl
    u := fun t => if t.1 = 0 then i1 else j2
    w := fun t => if t.1 = 0 then i2 else j1
    hu := fun t => by fin_cases t <;> simp <;> omega
    hw := fun t => by fin_cases t <;> simp <;> omega
    hne := fun t => by fin_cases t <;> simp <;> omega
    hbridge := fun t => by
      fin_cases t
      · simpa using he2
      · simpa using G.symm he1
  }
  have hf0 : Γ.fwdDist 0 = a1 := by
    simp only [QuotientCycle.fwdDist, Γ, Fin.val_zero, ite_true]
    have : i2 + C1.length - i1 = a1 + C1.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hb0 : Γ.bwdDist 0 = b1 := by simp [QuotientCycle.bwdDist, hf0, Γ, b1]
  have hf1 : Γ.fwdDist 1 = b2 := by
    simp only [QuotientCycle.fwdDist, Γ, Fin.val_one, Nat.one_ne_zero, ite_false]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hb1 : Γ.bwdDist 1 = a2 := by
    simp only [QuotientCycle.bwdDist, hf1, Γ, Fin.val_one, Nat.one_ne_zero, ite_false]
    omega
  have hS00 := quotient_cycle_matching_multislot Γ ∅
  have hS10 := quotient_cycle_matching_multislot Γ {0}
  have hS01 := quotient_cycle_matching_multislot Γ {1}
  have hS11 := quotient_cycle_matching_multislot Γ {0, 1}
  have hbase : Γ.baseLen = 2 + min a1 b1 + min a2 b2 := by
    simp only [QuotientCycle.baseLen, Fin.sum_univ_two, QuotientCycle.shortArc, hf0, hb0, hf1, hb1]
    omega
  have hd0 : Γ.slotDelta 0 = max a1 b1 - min a1 b1 := by
    simp [QuotientCycle.slotDelta, QuotientCycle.longArc, QuotientCycle.shortArc, hf0, hb0]
  have hd1 : Γ.slotDelta 1 = max a2 b2 - min a2 b2 := by
    simp [QuotientCycle.slotDelta, QuotientCycle.longArc, QuotientCycle.shortArc, hf1, hb1,
      min_comm, max_comm]
  -- Extract the 4 lengths by case-splitting on a1 ≤ b1 and a2 ≤ b2
  have h00' : HasCycleLen G (min a1 b1 + min a2 b2 + 2) := by
    simpa [hbase, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hS00
  have h10' : HasCycleLen G (max a1 b1 + min a2 b2 + 2) := by
    have : Γ.baseLen + ∑ t ∈ ({0} : Finset (Fin 2)), Γ.slotDelta t = max a1 b1 + min a2 b2 + 2 := by
      rw [Finset.sum_singleton, hbase, hd0]; omega
    rwa [this] at hS10
  have h01' : HasCycleLen G (min a1 b1 + max a2 b2 + 2) := by
    have : Γ.baseLen + ∑ t ∈ ({1} : Finset (Fin 2)), Γ.slotDelta t = min a1 b1 + max a2 b2 + 2 := by
      rw [Finset.sum_singleton, hbase, hd1]; omega
    rwa [this] at hS01
  have h11' : HasCycleLen G (max a1 b1 + max a2 b2 + 2) := by
    have : Γ.baseLen + ∑ t ∈ ({0, 1} : Finset (Fin 2)), Γ.slotDelta t = max a1 b1 + max a2 b2 + 2 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hbase, hd0, hd1]; omega
    rwa [this] at hS11
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩
  · by_cases c1 : a1 ≤ b1 <;> by_cases c2 : a2 ≤ b2
    · simpa [min_eq_left c1, min_eq_left c2] using h00'
    · have c2' : b2 ≤ a2 := by omega
      simpa [min_eq_left c1, max_eq_left c2'] using h01'
    · have c1' : b1 ≤ a1 := by omega
      simpa [max_eq_left c1', min_eq_left c2] using h10'
    · have c1' : b1 ≤ a1 := by omega
      have c2' : b2 ≤ a2 := by omega
      simpa [max_eq_left c1', max_eq_left c2'] using h11'
  · by_cases c1 : a1 ≤ b1 <;> by_cases c2 : a2 ≤ b2
    · simpa [min_eq_left c1, max_eq_right c2] using h01'
    · have c2' : b2 ≤ a2 := by omega
      simpa [min_eq_left c1, min_eq_right c2'] using h00'
    · have c1' : b1 ≤ a1 := by omega
      simpa [max_eq_left c1', max_eq_right c2] using h11'
    · have c1' : b1 ≤ a1 := by omega
      have c2' : b2 ≤ a2 := by omega
      simpa [max_eq_left c1', min_eq_right c2'] using h10'
  · by_cases c1 : a1 ≤ b1 <;> by_cases c2 : a2 ≤ b2
    · simpa [max_eq_right c1, min_eq_left c2] using h10'
    · have c2' : b2 ≤ a2 := by omega
      simpa [max_eq_right c1, max_eq_left c2'] using h11'
    · have c1' : b1 ≤ a1 := by omega
      simpa [min_eq_right c1', min_eq_left c2] using h00'
    · have c1' : b1 ≤ a1 := by omega
      have c2' : b2 ≤ a2 := by omega
      simpa [min_eq_right c1', max_eq_left c2'] using h01'
  · by_cases c1 : a1 ≤ b1 <;> by_cases c2 : a2 ≤ b2
    · simpa [max_eq_right c1, max_eq_right c2] using h11'
    · have c2' : b2 ≤ a2 := by omega
      simpa [max_eq_right c1, min_eq_right c2'] using h10'
    · have c1' : b1 ≤ a1 := by omega
      simpa [min_eq_right c1', max_eq_right c2] using h01'
    · have c1' : b1 ≤ a1 := by omega
      have c2' : b2 ≤ a2 := by omega
      simpa [min_eq_right c1', min_eq_right c2'] using h00'

/-- **Theorem 6 (Bridge-Pair Parity Breaking)**:
If either `C_1` or `C_2` has odd length, the 4-way bridge-pair merged spectrum
necessarily contains both an even simple cycle and an odd simple cycle. -/
theorem two_cycle_bridge_pair_parity_break {V : Type*} {G : SimpleGraph V}
    {C1 C2 : List V} (hC1 : IsSimpleCycle G C1) (hC2 : IsSimpleCycle G C2)
    (hdisj : ∀ v ∈ C1, v ∉ C2)
    {i1 i2 j1 j2 : ℕ} (hi1 : i1 < i2) (hi2 : i2 < C1.length)
    (hj1 : j1 < j2) (hj2 : j2 < C2.length)
    (he1 : G.Adj C1[i1] C2[j1]) (he2 : G.Adj C1[i2] C2[j2])
    (hodd : C1.length % 2 = 1 ∨ C2.length % 2 = 1) :
    (∃ L, HasCycleLen G L ∧ L % 2 = 0) ∧ (∃ L, HasCycleLen G L ∧ L % 2 = 1) := by
  obtain ⟨h11, h12, h21, _, _, _⟩ :=
    two_cycle_bridge_pair_four_spectrum hC1 hC2 hdisj hi1 hi2 hj1 hj2 he1 he2
  rcases hodd with h1 | h2
  · by_cases hp : (i2 - i1 + (j2 - j1) + 2) % 2 = 0
    · exact ⟨⟨_, h11, hp⟩, ⟨_, h21, by omega⟩⟩
    · exact ⟨⟨_, h21, by omega⟩, ⟨_, h11, by omega⟩⟩
  · by_cases hp : (i2 - i1 + (j2 - j1) + 2) % 2 = 0
    · exact ⟨⟨_, h11, hp⟩, ⟨_, h12, by omega⟩⟩
    · exact ⟨⟨_, h12, by omega⟩, ⟨_, h11, by omega⟩⟩

/-- **Theorem 7 (3-Bridge K_{3,3}-Subdivision 12-Cycle Spectrum)**:
Two vertex-disjoint simple cycles `C_1, C_2` linked by 3 vertex-disjoint matching cross-edges
at ordered indices `i1 < i2 < i3` on `C_1` and `j1 < j2 < j3` on `C_2` yield all 3 coupled
4-way bridge-pair spectra (12 explicit merged simple cycles). -/
theorem two_cycle_triple_bridge_twelve_spectrum {V : Type*} {G : SimpleGraph V}
    {C1 C2 : List V} (hC1 : IsSimpleCycle G C1) (hC2 : IsSimpleCycle G C2)
    (hdisj : ∀ v ∈ C1, v ∉ C2)
    {i1 i2 i3 j1 j2 j3 : ℕ}
    (hi12 : i1 < i2) (hi23 : i2 < i3) (hi3 : i3 < C1.length)
    (hj12 : j1 < j2) (hj23 : j2 < j3) (hj3 : j3 < C2.length)
    (he1 : G.Adj C1[i1] C2[j1]) (he2 : G.Adj C1[i2] C2[j2]) (he3 : G.Adj C1[i3] C2[j3]) :
    -- Pair (1, 2)
    (HasCycleLen G ((i2 - i1) + (j2 - j1) + 2) ∧
     HasCycleLen G ((i2 - i1) + (C2.length - (j2 - j1)) + 2) ∧
     HasCycleLen G ((C1.length - (i2 - i1)) + (j2 - j1) + 2) ∧
     HasCycleLen G ((C1.length - (i2 - i1)) + (C2.length - (j2 - j1)) + 2)) ∧
    -- Pair (2, 3)
    (HasCycleLen G ((i3 - i2) + (j3 - j2) + 2) ∧
     HasCycleLen G ((i3 - i2) + (C2.length - (j3 - j2)) + 2) ∧
     HasCycleLen G ((C1.length - (i3 - i2)) + (j3 - j2) + 2) ∧
     HasCycleLen G ((C1.length - (i3 - i2)) + (C2.length - (j3 - j2)) + 2)) ∧
    -- Pair (1, 3)
    (HasCycleLen G ((i3 - i1) + (j3 - j1) + 2) ∧
     HasCycleLen G ((i3 - i1) + (C2.length - (j3 - j1)) + 2) ∧
     HasCycleLen G ((C1.length - (i3 - i1)) + (j3 - j1) + 2) ∧
     HasCycleLen G ((C1.length - (i3 - i1)) + (C2.length - (j3 - j1)) + 2)) := by
  have p12 := two_cycle_bridge_pair_four_spectrum hC1 hC2 hdisj hi12 (by omega) hj12 (by omega) he1 he2
  have p23 := two_cycle_bridge_pair_four_spectrum hC1 hC2 hdisj hi23 hi3 hj23 hj3 he2 he3
  have p13 := two_cycle_bridge_pair_four_spectrum hC1 hC2 hdisj (by omega) hi3 (by omega) hj3 he1 he3
  exact ⟨⟨p12.1, p12.2.1, p12.2.2.1, p12.2.2.2.1⟩,
         ⟨p23.1, p23.2.1, p23.2.2.1, p23.2.2.2.1⟩,
         ⟨p13.1, p13.2.1, p13.2.2.1, p13.2.2.2.1⟩⟩

/-! ### Section 5: Brown-Complete Octave-Forcing & Control-System Separation -/

/-- Every integer interval `[a, 2a]` with `a ≥ 4` contains a power of 2 (`2^k`, `k ≥ 2`). -/
lemma exists_pow2_in_dyadic_interval (a : ℕ) (ha : 4 ≤ a) :
    ∃ k : ℕ, 2 ≤ k ∧ a ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * a := by
  induction a using Nat.strong_induction_on with
  | h n ih =>
    by_cases h8 : n ≤ 8
    · by_cases h4 : n = 4
      · exact ⟨2, le_rfl, by omega, by omega⟩
      · exact ⟨3, by omega, by omega, by omega⟩
    · have hhalf : 4 ≤ (n + 1) / 2 := by omega
      have hlt : (n + 1) / 2 < n := by omega
      obtain ⟨k, hk, hlo, hhi⟩ := ih ((n + 1) / 2) hlt hhalf
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-- Brown completeness with step `s` (`s = 1` or `s = 2`):
Every multiple `s * m ≤ ∑_{t < r} d t` is realized as a subset sum `∑_{t ∈ S} d t`. -/
lemma brown_complete_subset_sum (s : ℕ) (hs : 0 < s) :
    ∀ (r : ℕ) (d : Fin r → ℕ),
      (∀ t : Fin r, s ∣ d t) →
      (∀ t : Fin r, d t ≤ s + ∑ j : Fin r with j.1 < t.1, d j) →
      ∀ m : ℕ, s * m ≤ ∑ t : Fin r, d t →
        ∃ S : Finset (Fin r), ∑ t ∈ S, d t = s * m := by
  intro r
  induction r with
  | zero =>
    intro d _ _ m hm
    have : m = 0 := by simp at hm; nlinarith
    exact ⟨∅, by simp [this]⟩
  | succ n ih =>
    intro d hdiv hbrown m hm
    let d' : Fin n → ℕ := fun j => d j.castSucc
    have hdiv' : ∀ j : Fin n, s ∣ d' j := fun j => hdiv j.castSucc
    have hbrown' : ∀ j : Fin n, d' j ≤ s + ∑ i : Fin n with i.1 < j.1, d' i := by
      intro j
      have h := hbrown j.castSucc
      have hsum_eq : (∑ i : Fin (n + 1) with i.1 < j.castSucc.1, d i) =
          ∑ i : Fin n with i.1 < j.1, d' i := by
        refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i1 _ i2 _ heq; exact Fin.castSucc_inj.mp heq
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, by omega⟩, by simp [hi], rfl⟩
        · intro i _; rfl
      simpa [d', hsum_eq] using h
    have hlast_sum : (∑ i : Fin (n + 1) with i.1 < (Fin.last n).1, d i) = ∑ j : Fin n, d' j := by
      refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
      · intro j _; simp [Fin.is_lt]
      · intro j1 _ j2 _ heq; exact Fin.castSucc_inj.mp heq
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩
      · intro j _; rfl
    have hlast_le : d (Fin.last n) ≤ s + ∑ j : Fin n, d' j := by
      simpa [hlast_sum] using hbrown (Fin.last n)
    have htot : ∑ t : Fin (n + 1), d t = (∑ j : Fin n, d' j) + d (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
    by_cases hle : s * m ≤ ∑ j : Fin n, d' j
    · obtain ⟨S', hS'⟩ := ih d' hdiv' hbrown' m hle
      refine ⟨S'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, ?_⟩
      simpa [d'] using hS'
    · obtain ⟨q, hq⟩ := hdiv (Fin.last n)
      have hqm : q ≤ m := by
        have : s * q ≤ s * m := by omega
        exact Nat.le_of_mul_le_mul_left this hs
      have hrem : s * (m - q) ≤ ∑ j : Fin n, d' j := by
        rw [Nat.mul_sub_left_distrib]
        omega
      obtain ⟨S', hS'⟩ := ih d' hdiv' hbrown' (m - q) hrem
      let S := insert (Fin.last n) (S'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
      have hnotmem : Fin.last n ∉ S'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        simp [Fin.castSucc_ne_last]
      refine ⟨S, ?_⟩
      rw [Finset.sum_insert hnotmem, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      change d (Fin.last n) + ∑ j ∈ S', d' j = s * m
      rw [hS', hq, Nat.mul_sub_left_distrib]
      have : s * q ≤ s * m := Nat.mul_le_mul_left s hqm
      omega

/-- **Theorem 9 (Quotient-Cycle Brown-Complete Octave Forcing → 2^k-Cycle)**:
If a quotient `r`-cycle `Γ` in `G / F` has step `s ∈ {1, 2}` dividing `Γ.baseLen` and every
`Γ.slotDelta t`, satisfies Brown completeness (`Δ_t ≤ s + ∑_{j < t} Δ_j`), and satisfies the
exact octave-span inequality `∑ |C_t| ≥ r + 3 ∑ a_t` (equivalently `B_max ≥ 2 B_0`),
then `G` unconditionally contains a simple cycle of length `2^k` (`k ≥ 2`). -/
theorem quotient_cycle_brown_complete_hasPower {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r) (s : ℕ) (hs : s = 1 ∨ s = 2)
    (hdiv_base : s ∣ Γ.baseLen)
    (hdiv_delta : ∀ t : Fin r, s ∣ Γ.slotDelta t)
    (hbrown : ∀ t : Fin r, Γ.slotDelta t ≤ s + ∑ j : Fin r with j.1 < t.1, Γ.slotDelta j)
    (hoctave : r + 3 * ∑ t : Fin r, Γ.shortArc t ≤ ∑ t : Fin r, (Γ.cyc t).length) :
    HasPow2Cycle G := by
  have hbase_ge4 : 4 ≤ Γ.baseLen := by
    have hge : r ≤ ∑ t : Fin r, Γ.shortArc t := by
      calc r = ∑ _t : Fin r, (1 : ℕ) := by simp
        _ ≤ ∑ t : Fin r, Γ.shortArc t := Finset.sum_le_sum fun t _ => by
            have := (Γ.fwdDist_pos_lt t).1
            have := (Γ.bwdDist_pos_lt t).1
            unfold QuotientCycle.shortArc; omega
    have := Γ.hr
    unfold QuotientCycle.baseLen; omega
  have hspan : Γ.baseLen ≤ ∑ t : Fin r, Γ.slotDelta t := by
    have hsum_eq : ∑ t : Fin r, (Γ.cyc t).length =
        2 * (∑ t : Fin r, Γ.shortArc t) + ∑ t : Fin r, Γ.slotDelta t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      have h1 := Γ.slotDelta_eq t
      have h2 := Γ.short_add_long t
      unfold QuotientCycle.shortArc QuotientCycle.longArc at h2 ⊢
      omega
    unfold QuotientCycle.baseLen
    omega
  obtain ⟨k, hk, hlo, hhi⟩ := exists_pow2_in_dyadic_interval Γ.baseLen hbase_ge4
  have hdiv_pow : s ∣ 2 ^ k := by
    rcases hs with rfl | rfl
    · exact one_dvd _
    · exact dvd_pow_self 2 (by omega)
  have hdiv_diff : s ∣ (2 ^ k - Γ.baseLen) := Nat.dvd_sub hdiv_pow hdiv_base
  obtain ⟨m, hm⟩ := hdiv_diff
  have hs_pos : 0 < s := by rcases hs with rfl | rfl <;> omega
  have hm_le : s * m ≤ ∑ t : Fin r, Γ.slotDelta t := by omega
  obtain ⟨S, hS⟩ := brown_complete_subset_sum s hs_pos r Γ.slotDelta hdiv_delta hbrown m hm_le
  have hcyc := quotient_cycle_matching_multislot Γ S
  have hlen : Γ.baseLen + ∑ t ∈ S, Γ.slotDelta t = 2 ^ k := by omega
  rw [hlen] at hcyc
  exact ⟨k, hk, hcyc⟩

/-- **Theorem 10 (Control-System Dyadic vs Triadic Separation)**:
(i) Every even dyadic interval `[2a, 4a]` (`a ≥ 2`) contains a power of 2 (`2^k`, `k ≥ 2`);
(ii) For every `m ≥ 2`, the dyadic interval `[3^m + 1, 2 * (3^m + 1)]` contains a power of 2
(`2^k`, `k ≥ 2`) and ZERO powers of 3 (`3^j`). -/
theorem control_system_dyadic_vs_triadic_separation :
    (∀ a : ℕ, 2 ≤ a → ∃ k : ℕ, 2 ≤ k ∧ 2 * a ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * a) ∧
    (∀ m : ℕ, 2 ≤ m →
      (∃ k : ℕ, 2 ≤ k ∧ 3 ^ m + 1 ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * (3 ^ m + 1)) ∧
      (∀ j : ℕ, ¬(3 ^ m + 1 ≤ 3 ^ j ∧ 3 ^ j ≤ 2 * (3 ^ m + 1)))) := by
  constructor
  · intro a ha
    obtain ⟨k, hk, h1, h2⟩ := exists_pow2_in_dyadic_interval (2 * a) (by omega)
    exact ⟨k, hk, h1, by omega⟩
  · intro m hm
    have h3m : 9 ≤ 3 ^ m := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm
    constructor
    · exact exists_pow2_in_dyadic_interval (3 ^ m + 1) (by omega)
    · intro j ⟨hlo, hhi⟩
      by_cases hjm : j ≤ m
      · have : 3 ^ j ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hjm
        omega
      · have hj1 : m + 1 ≤ j := by omega
        have : 3 * 3 ^ m ≤ 3 ^ j := by
          calc 3 * 3 ^ m = 3 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj1
        omega

/-! ### Section 6: Honest-Failure Protocol — Exact Obstruction Localization -/

/-- **Theorem 11 (Antipodal Slot Collapse Obstruction)**:
If cycle `t` in `Γ` has even length `2 * d` and antipodal matching attachments (`shortArc t = d`),
then `slotDelta t = 0` (the slot contributes zero length adjustment). -/
theorem antipodal_slot_collapse_obstruction {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r) (t : Fin r) (d : ℕ)
    (heven : (Γ.cyc t).length = 2 * d) (hantipodal : Γ.shortArc t = d) :
    Γ.slotDelta t = 0 := by
  rw [Γ.slotDelta_eq t, heven, hantipodal]
  omega

/-- **Theorem 12 (Single-Quotient-Cycle Span Deficit Wall)**:
If every cycle `t` along a quotient `r`-cycle `Γ` has attachment distance `3 * a_t > |C_t| - 1`
(i.e. `|C_t| ≤ 3 * a_t`), then `Γ.maxLen < 2 * Γ.baseLen` — a single quotient cycle cannot
span a full dyadic octave `[B_0, 2 B_0]`. -/
theorem single_quotient_cycle_span_deficit_wall {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (Γ : QuotientCycle G r)
    (hnear_anti : ∀ t : Fin r, (Γ.cyc t).length ≤ 3 * Γ.shortArc t) :
    Γ.maxLen < 2 * Γ.baseLen := by
  have hsum : ∑ t : Fin r, (Γ.cyc t).length ≤ 3 * ∑ t : Fin r, Γ.shortArc t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hnear_anti t
  have hmax : Γ.maxLen + ∑ t : Fin r, Γ.shortArc t = r + ∑ t : Fin r, (Γ.cyc t).length := by
    unfold QuotientCycle.maxLen
    rw [Nat.add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have := Γ.short_add_long t
    omega
  have hr := Γ.hr
  unfold QuotientCycle.baseLen
  omega

end E64Wave15Agent1

#print axioms E64Wave15Agent1.petersen_2factor_complement_regular2
#print axioms E64Wave15Agent1.cycle_cross_edge_count_parity
#print axioms E64Wave15Agent1.chord_switch_two_cycles_sum_identity
#print axioms E64Wave15Agent1.crossing_chords_k4_seven_cycles
#print axioms E64Wave15Agent1.two_cycle_bridge_pair_four_spectrum
#print axioms E64Wave15Agent1.two_cycle_bridge_pair_parity_break
#print axioms E64Wave15Agent1.two_cycle_triple_bridge_twelve_spectrum
#print axioms E64Wave15Agent1.quotient_cycle_matching_multislot
#print axioms E64Wave15Agent1.quotient_cycle_brown_complete_hasPower
#print axioms E64Wave15Agent1.control_system_dyadic_vs_triadic_separation
#print axioms E64Wave15Agent1.antipodal_slot_collapse_obstruction
#print axioms E64Wave15Agent1.single_quotient_cycle_span_deficit_wall
