import Wave10Agent10Metabelian

/-!
# Erdős Problem #64 — Wave 10 Free Agent #10 (`wave10_agent10`)
## Module 2: Unconditional Unbounded-`n` General Non-Cayley Closure
## Claw-Free Graphs with `δ(G) ≥ 4` and Line Graphs `L(H)` with `δ(H) ≥ 3`

Main verified results (arbitrary finite simple graphs, arbitrary expanders, zero symmetry/planarity/girth assumptions):
1. `pow2_in_double_interval` — Every `L ≥ 3` has `k ≥ 2` with `L ≤ 2^k ≤ 2*L`.
2. `c4Free_of_not_hasPow2Cycle` — Power-free implies `C_4`-free.
3. `clawFree_c4Free_minDeg4_unique_partner` — In any claw-free, `C_4`-free graph with `δ ≥ 4`,
   every edge `uv` has a unique common neighbor `w`.
4. `no_three_triangles_share_vertex` — In any claw-free, `C_4`-free graph, no three distinct triangles
   share a common vertex.
5. `triangleGraph_minDeg_ge_three` — The triangle-intersection graph `H` is nonempty with `δ(H) ≥ 3`.
6. `exists_chordless_cycle_of_minDeg2` — Every nonempty finite simple graph with `δ ≥ 2` has a
   chordless (induced) simple cycle of length `L ≥ 3`.
7. `chordless_triangle_cycle_lifts_interval` — A chordless `L`-cycle in `H` lifts to a simple
   `(L + s)`-cycle in `G` for every `0 ≤ s ≤ L`.
8. `clawFree_minDeg4_unconditional_hasPower` — **MASTER THEOREM 2**: Every nonempty finite simple
   claw-free graph `G` with `δ(G) ≥ 4` contains a simple `2^k`-cycle (`k ≥ 2`).
9. `lineGraph_minDeg3_unconditional_hasPower` — **COROLLARY 2A**: Every line graph `L(H)` of a
   nonempty finite simple graph `H` with `δ(H) ≥ 3` contains a simple `2^k`-cycle (`k ≥ 2`).
-/

namespace E64Wave10Agent10

open SimpleGraph

theorem pow2_in_double_interval : ∀ L : ℕ, 3 ≤ L → ∃ k : ℕ, 2 ≤ k ∧ L ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro hL
      by_cases h4 : L ≤ 4
      · exact ⟨2, le_rfl, by omega, by omega⟩
      · have hhalf : 3 ≤ (L + 1) / 2 := by omega
        have hlt : (L + 1) / 2 < L := by omega
        obtain ⟨k, hk, hlo, hhi⟩ := ih ((L + 1) / 2) hlt hhalf
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega

def ClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c

def C4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
    ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

theorem c4Free_of_not_hasPow2Cycle {V : Type*} {G : SimpleGraph V}
    (hnp : ¬ HasPow2Cycle G) : C4Free G := by
  intro a b c d hab hbc hcd hda hac hbd ⟨h1, h2, h3, h4⟩
  apply hnp
  refine hasPow2Cycle_of_c4 ?_
  let f : Fin 4 → V := ![a, b, c, d]
  refine hasCycleLen_of_fin (by decide) f ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact hab hij | exact hac hij | exact hda hij.symm |
      exact hab hij.symm | exact hbc hij | exact hbd hij |
      exact hac hij.symm | exact hbc hij.symm | exact hcd hij |
      exact hda hij | exact hbd hij.symm | exact hcd hij.symm
  · intro i
    fin_cases i <;> simp [f] <;> assumption

lemma c4Free_neighbor_unique {V : Type*} {G : SimpleGraph V} (hc4 : C4Free G)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) : b = c := by
  by_contra hbc
  exact hc4 v b a c (G.ne_of_adj hvb) (G.ne_of_adj hab).symm (G.ne_of_adj hac)
    (G.ne_of_adj hvc).symm (G.ne_of_adj hva) hbc ⟨hvb, hab.symm, hac, hvc.symm⟩

theorem clawFree_c4Free_minDeg4_unique_partner {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hclaw : ClawFree G) (hc4 : C4Free G) (hdeg : ∀ v : V, 4 ≤ G.degree v)
    {u v : V} (huv : G.Adj u v) :
    ∃! w : V, G.Adj u w ∧ G.Adj v w := by
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
  have hcard : 4 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; exact hdeg v
  have hrem_card : 3 ≤ ((G.neighborFinset v).erase u).card := by
    rw [Finset.card_erase_of_mem hu_mem]; omega
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase u).card)
  have hau : a ≠ u := (Finset.mem_erase.mp ha_mem).1
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_erase.mp ha_mem).2
  have hex : ∃ w : V, G.Adj u w ∧ G.Adj v w := by
    by_cases hua : G.Adj u a
    · exact ⟨a, hua, hva⟩
    · have hrem2 : 2 ≤ (((G.neighborFinset v).erase u).erase a).card := by
        rw [Finset.card_erase_of_mem ha_mem]; omega
      obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset v).erase u).erase a).card)
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
      have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).2
      by_cases hub : G.Adj u b
      · exact ⟨b, hub, hvb⟩
      · have hab : G.Adj a b := by
          rcases hclaw v u a b huv.symm hva hvb hau.symm hba.symm hbu.symm with h | h | h
          · exact absurd h hua
          · exact h
          · exact absurd h hub
        have hrem3 : 1 ≤ ((((G.neighborFinset v).erase u).erase a).erase b).card := by
          rw [Finset.card_erase_of_mem hb_mem]; omega
        obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hrem3
        have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
        have hcu : c ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2).1
        have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2).2
        by_cases huc : G.Adj u c
        · exact ⟨c, huc, hvc⟩
        · have hac : G.Adj a c := by
            rcases hclaw v u a c huv.symm hva hvc hau.symm hca.symm hcu.symm with h | h | h
            · exact absurd h hua
            · exact h
            · exact absurd h huc
          exact absurd (c4Free_neighbor_unique hc4 hva hvb hvc hab hac) hcb.symm
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  by_contra hne
  exact hc4 u w v w' (G.ne_of_adj hw.1) (G.ne_of_adj hw.2).symm (G.ne_of_adj hw'.2)
    (G.ne_of_adj hw'.1).symm (G.ne_of_adj huv) hne ⟨hw.1, hw.2.symm, hw'.2, hw'.1.symm⟩

def Tri {V : Type*} (G : SimpleGraph V) :=
  {T : Finset V // T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y}

def triangleGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Tri G) where
  Adj T₁ T₂ := T₁ ≠ T₂ ∧ ∃ v : V, v ∈ T₁.1 ∧ v ∈ T₂.1
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ => ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma tri_inter_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hc4 : C4Free G)
    {T₁ T₂ : Tri G} (hne : T₁ ≠ T₂) {u v : V}
    (hu1 : u ∈ T₁.1) (hu2 : u ∈ T₂.1) (hv1 : v ∈ T₁.1) (hv2 : v ∈ T₂.1) : u = v := by
  by_contra huv
  have h1 : ∃ w₁ ∈ T₁.1, w₁ ≠ u ∧ w₁ ≠ v := by
    have hcard : 1 ≤ ((T₁.1.erase u).erase v).card := by
      have hv_er : v ∈ T₁.1.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv1⟩
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hu1, T₁.2.1]
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hcard
    exact ⟨w₁, (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).2,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1, (Finset.mem_erase.mp hw₁).1⟩
  have h2 : ∃ w₂ ∈ T₂.1, w₂ ≠ u ∧ w₂ ≠ v := by
    have hcard : 1 ≤ ((T₂.1.erase u).erase v).card := by
      have hv_er : v ∈ T₂.1.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv2⟩
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hu2, T₂.2.1]
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp hcard
    exact ⟨w₂, (Finset.mem_erase.mp (Finset.mem_erase.mp hw₂).2).2,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw₂).2).1, (Finset.mem_erase.mp hw₂).1⟩
  obtain ⟨w₁, hw₁_mem, hw₁u, hw₁v⟩ := h1
  obtain ⟨w₂, hw₂_mem, hw₂u, hw₂v⟩ := h2
  by_cases hw : w₁ = w₂
  · subst hw
    apply hne; apply Subtype.ext
    have hs1 : ({u, v, w₁} : Finset V) ⊆ T₁.1 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hs2 : ({u, v, w₁} : Finset V) ⊆ T₂.1 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({u, v, w₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hw₁u.symm]),
          Finset.card_insert_of_notMem (by simp [hw₁v.symm]), Finset.card_singleton]
    rw [← Finset.eq_of_subset_of_card_le hs1 (by rw [T₁.2.1, hc3]),
        ← Finset.eq_of_subset_of_card_le hs2 (by rw [T₂.2.1, hc3])]
  · exact hc4 u w₁ v w₂ hw₁u.symm hw₁v hw₂v.symm hw₂u huv hw
      ⟨T₁.2.2 u hu1 w₁ hw₁_mem hw₁u.symm, T₁.2.2 w₁ hw₁_mem v hv1 hw₁v,
       T₂.2.2 v hv2 w₂ hw₂_mem hw₂v.symm, T₂.2.2 w₂ hw₂_mem u hu2 hw₂u⟩

theorem no_three_triangles_share_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hclaw : ClawFree G) (hc4 : C4Free G)
    {T₁ T₂ T₃ : Tri G} (h12 : T₁ ≠ T₂) (h23 : T₂ ≠ T₃) (h13 : T₁ ≠ T₃)
    {v : V} (hv1 : v ∈ T₁.1) (hv2 : v ∈ T₂.1) (hv3 : v ∈ T₃.1) : False := by
  have hex_pair : ∀ (T : Tri G), v ∈ T.1 → ∃ a b : V, a ∈ T.1 ∧ b ∈ T.1 ∧ a ≠ v ∧ b ≠ v ∧ a ≠ b := by
    intro T hv
    have hc2 : (T.1.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, T.2.1]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (T.1.erase v).card)
    have hc1 : ((T.1.erase v).erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hc2]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((T.1.erase v).erase a).card)
    exact ⟨a, b, (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2,
      (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1,
      (Finset.mem_erase.mp hb).1.symm⟩
  obtain ⟨a₁, b₁, ha₁, hb₁, ha₁v, hb₁v, ha₁b₁⟩ := hex_pair T₁ hv1
  obtain ⟨a₂, b₂, ha₂, hb₂, ha₂v, hb₂v, ha₂b₂⟩ := hex_pair T₂ hv2
  obtain ⟨a₃, b₃, ha₃, hb₃, ha₃v, hb₃v, ha₃b₃⟩ := hex_pair T₃ hv3
  have ha12 : a₁ ≠ a₂ := fun h => ha₁v (tri_inter_unique hc4 h12 ha₁ (h ▸ ha₂) hv1 hv2)
  have ha23 : a₂ ≠ a₃ := fun h => ha₂v (tri_inter_unique hc4 h23 ha₂ (h ▸ ha₃) hv2 hv3)
  have ha13 : a₁ ≠ a₃ := fun h => ha₁v (tri_inter_unique hc4 h13 ha₁ (h ▸ ha₃) hv1 hv3)
  have hva₁ : G.Adj v a₁ := T₁.2.2 v hv1 a₁ ha₁ ha₁v.symm
  have hvb₁ : G.Adj v b₁ := T₁.2.2 v hv1 b₁ hb₁ hb₁v.symm
  have hva₂ : G.Adj v a₂ := T₂.2.2 v hv2 a₂ ha₂ ha₂v.symm
  have hvb₂ : G.Adj v b₂ := T₂.2.2 v hv2 b₂ hb₂ hb₂v.symm
  have hva₃ : G.Adj v a₃ := T₃.2.2 v hv3 a₃ ha₃ ha₃v.symm
  have hab₁ : G.Adj a₁ b₁ := T₁.2.2 a₁ ha₁ b₁ hb₁ ha₁b₁
  have hab₂ : G.Adj a₂ b₂ := T₂.2.2 a₂ ha₂ b₂ hb₂ ha₂b₂
  rcases hclaw v a₁ a₂ a₃ hva₁ hva₂ hva₃ ha12 ha23 ha13 with h | h | h
  · have : b₁ = a₂ := c4Free_neighbor_unique hc4 hva₁ hvb₁ hva₂ hab₁ h
    exact hb₁v (tri_inter_unique hc4 h12 hb₁ (this ▸ ha₂) hv1 hv2)
  · have : b₂ = a₃ := c4Free_neighbor_unique hc4 hva₂ hvb₂ hva₃ hab₂ h
    exact hb₂v (tri_inter_unique hc4 h23 hb₂ (this ▸ ha₃) hv2 hv3)
  · have : b₁ = a₃ := c4Free_neighbor_unique hc4 hva₁ hvb₁ hva₃ hab₁ h
    exact hb₁v (tri_inter_unique hc4 h13 hb₁ (this ▸ ha₃) hv1 hv3)

theorem triangleGraph_minDeg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hclaw : ClawFree G) (hc4 : C4Free G) (hdeg : ∀ v : V, 4 ≤ G.degree v) :
    let H := triangleGraph G
    letI : DecidableRel H.Adj := Classical.decRel H.Adj
    ∀ T : Tri G, 3 ≤ H.degree T := by
  classical
  intro H T
  have hother : ∀ x ∈ T.1, ∃ T' : Tri G, T' ≠ T ∧ x ∈ T'.1 := by
    intro x hx
    have hcard_x : 4 ≤ (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg x
    have hdiff : 2 ≤ ((G.neighborFinset x) \ (T.1.erase x)).card := by
      have hsub : (T.1.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, T.2.1]
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset x) (T.1.erase x)
      have hle : ((G.neighborFinset x) ∩ (T.1.erase x)).card ≤ (T.1.erase x).card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x) \ (T.1.erase x)).card)
    have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_sdiff.mp hu).1
    have hu_notT : u ∉ T.1 := by
      intro huT
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_erase.mpr ⟨(G.ne_of_adj hxu).symm, huT⟩)
    obtain ⟨w, ⟨hxw, huw⟩, _⟩ := clawFree_c4Free_minDeg4_unique_partner hclaw hc4 hdeg hxu
    let S : Finset V := {x, u, w}
    have hScard : S.card = 3 := by
      have h1 : x ≠ u := G.ne_of_adj hxu
      have h2 : x ≠ w := G.ne_of_adj hxw
      have h3 : u ≠ w := G.ne_of_adj huw
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    have hSclq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
      intro a ha b hb hab
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hxu
      · exact hxw
      · exact hxu.symm
      · exact absurd rfl hab
      · exact huw
      · exact hxw.symm
      · exact huw.symm
      · exact absurd rfl hab
    refine ⟨⟨S, hScard, hSclq⟩, ?_, by simp [S]⟩
    intro heq
    have : u ∈ T.1 := by
      have huS : u ∈ S := by simp [S]
      rwa [← congrArg Subtype.val heq]
    exact hu_notT this
  choose f hf_ne hf_mem using fun (x : T.1) => hother x.1 x.2
  rw [← H.card_neighborFinset_eq_degree]
  have hinj : Function.Injective (fun x : T.1 => f x) := by
    intro x y hxy
    apply Subtype.ext
    exact tri_inter_unique hc4 (hf_ne x) (hf_mem x) x.2 (hxy ▸ hf_mem y) y.2
  have hle : Fintype.card T.1 ≤ (H.neighborFinset T).card := by
    have hmap : (Finset.univ.image (fun x : T.1 => f x)) ⊆ H.neighborFinset T := by
      intro T' hT'
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT'
      exact (H.mem_neighborFinset T (f x)).mpr ⟨(hf_ne x).symm, x.1, x.2, hf_mem x⟩
    calc Fintype.card T.1 = (Finset.univ : Finset T.1).card := rfl
      _ = (Finset.univ.image (fun x : T.1 => f x)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (H.neighborFinset T).card := Finset.card_le_card hmap
  have hcard3 : Fintype.card T.1 = 3 := by rw [Fintype.card_coe, T.2.1]
  omega

structure ChordlessCycle {W : Type*} (H : SimpleGraph W) where
  len : ℕ
  hlen : 3 ≤ len
  vert : Fin len → W
  hinj : Function.Injective vert
  hadj : ∀ i : Fin len, H.Adj (vert i) (vert ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩)
  hchordless : ∀ i j : Fin len, H.Adj (vert i) (vert j) →
    (i.val + 1) % len = j.val ∨ (j.val + 1) % len = i.val

theorem exists_fin_cycle_of_minDeg2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ w : W, 2 ≤ H.degree w) :
    ∃ (L : ℕ), 3 ≤ L ∧ ∃ (f : Fin L → W), Function.Injective f ∧
      ∀ i : Fin L, H.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let IsPathList (l : List W) : Prop :=
    l.Nodup ∧ 1 ≤ l.length ∧ ∀ (i : ℕ) (h : i + 1 < l.length), H.Adj l[i] l[i + 1]
  have hex_len : ∃ n : ℕ, ∃ l : List W, IsPathList l ∧ l.length = n := by
    obtain ⟨w₀⟩ := hne
    exact ⟨1, [w₀], ⟨List.nodup_singleton w₀, le_rfl, fun i hi => by simp at hi⟩, rfl⟩
  have hbound : ∀ n : ℕ, (∃ l : List W, IsPathList l ∧ l.length = n) → n ≤ Fintype.card W := by
    rintro n ⟨l, ⟨hnodup, _, _⟩, rfl⟩
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card W := rfl
  let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter
    (fun n => ∃ l : List W, IsPathList l ∧ l.length = n)
  have hS_ne : S.Nonempty := by
    obtain ⟨n, hn⟩ := hex_len
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound n hn)), hn⟩⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨l, ⟨hl_nodup, hl_pos, hl_adj⟩, hl_len⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm_max : ∀ l' : List W, IsPathList l' → l'.length ≤ m := by
    intro l' hl'
    have hmem' : l'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound l'.length ⟨l', hl', rfl⟩)), ⟨l', hl', rfl⟩⟩
    exact Finset.le_max' S l'.length hmem'
  let v := l[m - 1]'(by omega)
  have hv_all_mem : ∀ u : W, H.Adj v u → u ∈ l := by
    intro u hvu
    by_contra hu_not
    let l' := l ++ [u]
    have hl'_nodup : l'.Nodup := by
      rw [List.nodup_append]
      exact ⟨hl_nodup, List.nodup_singleton u, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact fun h => hu_not (h ▸ ha)⟩
    have hl'_adj : ∀ (i : ℕ) (h : i + 1 < l'.length), H.Adj l'[i] l'[i + 1] := by
      intro i hi
      have hlen' : l'.length = m + 1 := by simp [l', hl_len]
      by_cases hi1 : i + 1 < m
      · have h1 : l'[i] = l[i]'(by omega) := List.getElem_append_left (by omega)
        have h2 : l'[i + 1] = l[i + 1]'(by omega) := List.getElem_append_left (by omega)
        rw [h1, h2]; exact hl_adj i (by omega)
      · have h1 : l'[i] = l[m - 1]'(by omega) := by
          rw [List.getElem_append_left (by omega)]; congr 1; omega
        have h2 : l'[i + 1] = u := by
          simp only [l', List.getElem_append_right (by omega : l.length ≤ i + 1)]
          have h0 : i + 1 - l.length = 0 := by omega
          simp [h0]
        rw [h1, h2]; exact hvu
    have hle := hm_max l' ⟨hl'_nodup, by simp [l'], hl'_adj⟩
    simp [l', hl_len] at hle
  have hdeg_v : 2 ≤ (H.neighborFinset v).card := by rw [H.card_neighborFinset_eq_degree]; exact hdeg v
  have hm_ge2 : 2 ≤ m := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset v).card)
    have hvu : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    have hu_mem : u ∈ l := hv_all_mem u hvu
    have huv : u ≠ v := (H.ne_of_adj hvu).symm
    by_contra hlt
    have hv_mem : v ∈ l := List.getElem_mem (by omega)
    cases hl_c : l with
    | nil => rw [hl_c] at hl_len; omega
    | cons x xs =>
        cases xs with
        | cons _ _ => rw [hl_c] at hl_len; simp at hl_len; omega
        | nil =>
            rw [hl_c] at hu_mem hv_mem
            simp only [List.mem_singleton] at hu_mem hv_mem
            exact huv (hu_mem.trans hv_mem.symm)
  let pred := l[m - 2]'(by omega)
  have hex_u : ∃ u ∈ H.neighborFinset v, u ≠ pred := by
    have hpos : 0 < ((H.neighborFinset v).erase pred).card := by
      by_cases hp : pred ∈ H.neighborFinset v
      · rw [Finset.card_erase_of_mem hp]; omega
      · rw [Finset.erase_eq_of_notMem hp]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
  obtain ⟨u, hu_nb, hu_ne_pred⟩ := hex_u
  have hvu : H.Adj v u := (H.mem_neighborFinset v u).mp hu_nb
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem (hv_all_mem u hvu)
  have hk_ne1 : k ≠ m - 1 := by
    intro h; apply H.ne_of_adj hvu
    have : u = v := by rw [← hk_eq]; simp [v, h]
    exact this.symm
  have hk_ne2 : k ≠ m - 2 := by
    intro h; apply hu_ne_pred
    rw [← hk_eq]; simp [pred, h]
  have hk_bound : k + 2 < m := by omega
  let L := m - k
  refine ⟨L, by omega, fun i => l[k + i.val]'(by omega), ?_, ?_⟩
  · intro i j hij
    have h1 := (List.nodup_iff_injective_getElem.mp hl_nodup) hij
    exact Fin.ext (by omega)
  · intro i
    by_cases hlast : i.val + 1 = L
    · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      have h1 : k + i.val = m - 1 := by omega
      simp only [hmod, Nat.add_zero]
      have hsrc : l[k + i.val]'(by omega) = v := by simp [v, h1]
      rw [hsrc, hk_eq]; exact hvu
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      have hstep := hl_adj (k + i.val) (by omega)
      simpa [Nat.add_assoc] using hstep

theorem exists_chordless_cycle_of_minDeg2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ w : W, 2 ≤ H.degree w) :
    Nonempty (ChordlessCycle H) := by
  classical
  let P (L : ℕ) : Prop := 3 ≤ L ∧ ∃ (f : Fin L → W), Function.Injective f ∧
    ∀ i : Fin L, H.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
  have hex : ∃ L, P L := exists_fin_cycle_of_minDeg2 H hne hdeg
  let L := Nat.find hex
  have hPL : P L := Nat.find_spec hex
  have hmin : ∀ L', L' < L → ¬ P L' := fun L' hlt => Nat.find_min hex hlt
  obtain ⟨hL3, f, hinj, hadj⟩ := hPL
  refine ⟨⟨L, hL3, f, hinj, hadj, ?_⟩⟩
  intro i j hij
  by_contra hnot
  have h1 : (i.val + 1) % L ≠ j.val := fun h => hnot (Or.inl h)
  have h2 : (j.val + 1) % L ≠ i.val := fun h => hnot (Or.inr h)
  have hne : i.val ≠ j.val := fun h => H.ne_of_adj hij (congrArg f (Fin.ext h))
  have hshort : ∀ (a b : Fin L), a.val < b.val → H.Adj (f a) (f b) →
      (a.val + 1) % L ≠ b.val → (b.val + 1) % L ≠ a.val → False := by
    intro a b hab hfab h1' h2'
    have hgap1 : a.val + 1 < b.val := by
      have hm : (a.val + 1) % L = a.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at h1'; omega
    have hgap2 : b.val - a.val + 1 < L := by
      by_contra hge
      have ha0 : a.val = 0 := by omega
      have hbL : b.val = L - 1 := by omega
      apply h2'
      rw [hbL, show L - 1 + 1 = L by omega, Nat.mod_self, ha0]
    let d := b.val - a.val + 1
    apply hmin d hgap2
    refine ⟨by omega, fun t => f ⟨a.val + t.val, by omega⟩, ?_, ?_⟩
    · intro t₁ t₂ ht
      have := hinj ht
      simp only [Fin.mk.injEq] at this
      exact Fin.ext (by omega)
    · intro t
      by_cases hlast : t.val + 1 = d
      · have hmod : (t.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
        have hbt : a.val + t.val = b.val := by omega
        simp only [hmod, Nat.add_zero]
        have heq1 : (⟨a.val + t.val, by omega⟩ : Fin L) = b := Fin.ext hbt
        have heq2 : (⟨a.val, by omega⟩ : Fin L) = a := Fin.ext rfl
        rw [heq1, heq2]; exact hfab.symm
      · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have hstep := hadj ⟨a.val + t.val, by omega⟩
        have hm' : (a.val + t.val + 1) % L = a.val + (t.val + 1) := Nat.mod_eq_of_lt (by omega)
        simpa [hm'] using hstep
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hshort i j hlt hij h1 h2
  · exact hshort j i hgt hij.symm h2 h1

theorem chordless_triangle_cycle_lifts_interval {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hclaw : ClawFree G) (hc4 : C4Free G)
    (C : ChordlessCycle (triangleGraph G)) (s : ℕ) (hs : s ≤ C.len) :
    HasCycleLen G (C.len + s) := by
  classical
  let L := C.len
  have hL : 3 ≤ L := C.hlen
  have hv_ex : ∀ i : Fin L, ∃ v : V, v ∈ (C.vert i).1 ∧
      v ∈ (C.vert ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).1 := fun i => (C.hadj i).2
  choose v hv_curr hv_next using hv_ex
  let prev (i : Fin L) : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : ∀ i : Fin L, (⟨((prev i).val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
    intro i; apply Fin.ext; simp only [prev]
    by_cases hi0 : i.val = 0
    · rw [hi0]; simp; exact Nat.mod_self L
    · have : (i.val + L - 1) % L = i.val - 1 := by
        have h1 : i.val + L - 1 = (i.val - 1) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
  have hv_prev_mem : ∀ i : Fin L, v (prev i) ∈ (C.vert i).1 := by
    intro i; have := hv_next (prev i); rwa [hprev_succ i] at this
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let j1 : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hi_ne_i1 : i ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp only [i1] at this
      by_cases hiL : i.val + 1 = L
      · rw [hiL, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hj_ne_j1 : j ≠ j1 := by
      intro h; have := congrArg Fin.val h; simp only [j1] at this
      by_cases hjL : j.val + 1 = L
      · rw [hjL, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    by_cases hj_i1 : j = i1
    · have hi_ne_j1 : i ≠ j1 := by
        intro h; have := congrArg Fin.val h; simp only [j1, hj_i1, i1] at this
        have hmod : ((i.val + 1) % L + 1) % L = (i.val + 2) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod] at this
        by_cases h1 : i.val + 2 < L
        · rw [Nat.mod_eq_of_lt h1] at this; omega
        · have : (i.val + 2) % L = i.val + 2 - L := by
            have hsub : i.val + 2 = (i.val + 2 - L) + L := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at this; omega
      exact no_three_triangles_share_vertex hclaw hc4
        (fun h => hi_ne_i1 (C.hinj h))
        (fun h => hj_ne_j1 (hj_i1 ▸ C.hinj h))
        (fun h => hi_ne_j1 (C.hinj h))
        (hv_curr i) (hv_next i) (hij ▸ hv_next j)
    · exact no_three_triangles_share_vertex hclaw hc4
        (fun h => hi_ne_i1 (C.hinj h))
        (fun h => hj_i1 (C.hinj h).symm)
        (fun h => hne (C.hinj h))
        (hv_curr i) (hv_next i) (hij ▸ hv_curr j)
  have hw_ex : ∀ i : Fin L, ∃ w : V, w ∈ (C.vert i).1 ∧ w ≠ v (prev i) ∧ w ≠ v i := by
    intro i
    have hne_pv : v (prev i) ≠ v i := fun h => by
      have hp := hv_inj h
      have hs' := hprev_succ i
      rw [hp] at hs'
      have := congrArg Fin.val hs'
      by_cases hiL : i.val + 1 = L
      · rw [hiL, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hcard : 1 ≤ (((C.vert i).1.erase (v (prev i))).erase (v i)).card := by
      have hmem2 : v i ∈ (C.vert i).1.erase (v (prev i)) :=
        Finset.mem_erase.mpr ⟨hne_pv.symm, hv_curr i⟩
      rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (hv_prev_mem i), (C.vert i).2.1]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    exact ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1⟩
  choose w hw_mem hw_ne_prev hw_ne_curr using hw_ex
  have hw_only : ∀ i j : Fin L, w i ∈ (C.vert j).1 → j = i := by
    intro i j hwij
    by_contra hji
    have hadj : (triangleGraph G).Adj (C.vert i) (C.vert j) :=
      ⟨fun h => hji (C.hinj h).symm, w i, hw_mem i, hwij⟩
    rcases C.hchordless i j hadj with h1 | h2
    · have hj_eq : j = ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      exact hw_ne_curr i (tri_inter_unique hc4 (fun h => hji (C.hinj h).symm)
        (hw_mem i) hwij (hv_curr i) (hj_eq ▸ hv_next i))
    · have hj_eq : j = prev i := by
        apply Fin.ext; simp only [prev]
        by_cases hjL : j.val + 1 = L
        · rw [hjL, Nat.mod_self] at h2; subst h2; simp; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          have : (i.val + L - 1) % L = j.val := by
            have hsub : i.val + L - 1 = j.val + L := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          exact this.symm
      exact hw_ne_prev i (tri_inter_unique hc4 (fun h => hji (C.hinj h).symm)
        (hw_mem i) hwij (hv_prev_mem i) (hj_eq ▸ hv_curr (prev i)))
  have hw_inj : Function.Injective w := fun i j hij =>
    (hw_only i j (hij ▸ hw_mem j)).symm
  have hw_disj_v : ∀ i j : Fin L, w i ≠ v j := by
    intro i j hij
    have h1 := hw_only i j (hij ▸ hv_curr j)
    have h2 := hw_only i ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ (hij ▸ hv_next j)
    have hjj1 : j = ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := h1.trans h2.symm
    have := congrArg Fin.val hjj1
    by_cases hjL : j.val + 1 = L
    · rw [hjL, Nat.mod_self] at this; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  let idx (r : ℕ) (hr : r < L) : Fin L := ⟨r, hr⟩
  let f : Fin (L + s) → V := fun t =>
    if h1 : t.val < 2 * s then
      if t.val % 2 = 0 then v (prev (idx (t.val / 2) (by omega)))
      else w (idx (t.val / 2) (by omega))
    else
      v (prev (idx (t.val - s) (by omega)))
  have hprev_inj : Function.Injective prev := fun i j h => by
    have := congrArg (fun x : Fin L => (⟨(x.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) h
    simpa [hprev_succ] using this
  have hvp_inj : Function.Injective (fun i => v (prev i)) := hv_inj.comp hprev_inj
  refine hasCycleLen_of_fin (by omega) f ?_ ?_
  · intro t₁ t₂ ht
    simp only [f] at ht
    split_ifs at ht with a1 a2 b1 b2 b3
    · have := hvp_inj ht; simp only [idx, Fin.mk.injEq] at this; exact Fin.ext (by omega)
    · exact absurd ht.symm (hw_disj_v _ _)
    · exact absurd ht (hw_disj_v _ _)
    · have := hw_inj ht; simp only [idx, Fin.mk.injEq] at this; exact Fin.ext (by omega)
    · have := hvp_inj ht; simp only [idx, Fin.mk.injEq] at this; exact Fin.ext (by omega)
    · exact absurd ht (hw_disj_v _ _)
    · have := hvp_inj ht; simp only [idx, Fin.mk.injEq] at this; exact Fin.ext (by omega)
    · exact absurd ht.symm (hw_disj_v _ _)
    · have := hvp_inj ht; simp only [idx, Fin.mk.injEq] at this; exact Fin.ext (by omega)
  · intro t
    have hsucc_prev : ∀ r : ℕ, (hr : r < L) →
        prev (idx ((r + 1) % L) (Nat.mod_lt _ (by omega))) = idx r hr := by
      intro r hr
      apply Fin.ext
      simp only [prev, idx]
      by_cases hrL : r + 1 = L
      · rw [hrL, Nat.mod_self]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        have hsub : r + 1 + L - 1 = r + L := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hstep_vw : ∀ r (hr : r < L), G.Adj (v (prev (idx r hr))) (w (idx r hr)) := fun r hr =>
      (C.vert (idx r hr)).2.2 _ (hv_prev_mem _) _ (hw_mem _) (hw_ne_prev _).symm
    have hstep_wv : ∀ r (hr : r < L), G.Adj (w (idx r hr)) (v (idx r hr)) := fun r hr =>
      (C.vert (idx r hr)).2.2 _ (hw_mem _) _ (hv_curr _) (hw_ne_curr _)
    have hstep_vv : ∀ r (hr : r < L), G.Adj (v (prev (idx r hr))) (v (idx r hr)) := fun r hr =>
      (C.vert (idx r hr)).2.2 _ (hv_prev_mem _) _ (hv_curr _) (fun h => by
        have hp := hv_inj h
        have hs' := hprev_succ (idx r hr)
        rw [hp] at hs'
        have := congrArg Fin.val hs'
        simp only [idx] at this
        by_cases hrL : r + 1 = L
        · rw [hrL, Nat.mod_self] at this; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    let t' : Fin (L + s) := ⟨(t.val + 1) % (L + s), Nat.mod_lt _ (by omega)⟩
    change G.Adj (f t) (f t')
    by_cases hlast : t.val + 1 = L + s
    · have ht'0 : t'.val = 0 := by simp [t', hlast]
      by_cases hs0 : s = 0
      · have hft : f t = v (prev (idx (L - 1) (by omega))) := by
          simp only [f, show ¬ (t.val < 2 * s) by omega, ↓reduceDIte]
          congr 2; apply Fin.ext; simp [idx]; omega
        have hft' : f t' = v (idx (L - 1) (by omega)) := by
          simp only [f, ht'0, show ¬ (0 < 2 * s) by omega, ↓reduceDIte]
          have h0 : idx (0 - s) (by omega) = idx ((L - 1 + 1) % L) (Nat.mod_lt _ (by omega)) := by
            apply Fin.ext; simp [idx, show L - 1 + 1 = L by omega]
          rw [h0, hsucc_prev]
        rw [hft, hft']; exact hstep_vv (L - 1) (by omega)
      · have hft' : f t' = v (idx (L - 1) (by omega)) := by
          simp only [f, ht'0, show (0 : ℕ) < 2 * s by omega, ↓reduceDIte, Nat.zero_mod, ↓reduceIte]
          have h0 : idx (0 / 2) (by omega) = idx ((L - 1 + 1) % L) (Nat.mod_lt _ (by omega)) := by
            apply Fin.ext; simp [idx, show L - 1 + 1 = L by omega]
          rw [h0, hsucc_prev]
        by_cases hsL : s = L
        · have hft : f t = w (idx (L - 1) (by omega)) := by
            simp only [f, show t.val < 2 * s by omega, ↓reduceDIte,
              show t.val % 2 ≠ 0 by omega, ↓reduceIte]
            congr 1; apply Fin.ext; simp [idx]; omega
          rw [hft, hft']; exact hstep_wv (L - 1) (by omega)
        · have hft : f t = v (prev (idx (L - 1) (by omega))) := by
            simp only [f, show ¬ (t.val < 2 * s) by omega, ↓reduceDIte]
            congr 2; apply Fin.ext; simp [idx]; omega
          rw [hft, hft']; exact hstep_vv (L - 1) (by omega)
    · have ht'v : t'.val = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases hlt : t.val < 2 * s
      · by_cases hev : t.val % 2 = 0
        · have hft : f t = v (prev (idx (t.val / 2) (by omega))) := by
            simp only [f, hlt, ↓reduceDIte, hev, ↓reduceIte]
          have hft' : f t' = w (idx (t.val / 2) (by omega)) := by
            simp only [f, ht'v, show t.val + 1 < 2 * s by omega, ↓reduceDIte,
              show (t.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
            congr 1; apply Fin.ext; simp [idx]; omega
          rw [hft, hft']; exact hstep_vw (t.val / 2) (by omega)
        · let r := t.val / 2
          have hr : r < L := by omega
          have hft : f t = w (idx r hr) := by
            simp only [f, hlt, ↓reduceDIte, hev, ↓reduceIte]
          have hft' : f t' = v (idx r hr) := by
            by_cases hlt' : t.val + 1 < 2 * s
            · simp only [f, ht'v, hlt', ↓reduceDIte, show (t.val + 1) % 2 = 0 by omega, ↓reduceIte]
              have hr1 : idx ((t.val + 1) / 2) (by omega) =
                  idx ((r + 1) % L) (Nat.mod_lt _ (by omega)) := by
                apply Fin.ext; simp only [idx, r]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hr1, hsucc_prev]
            · simp only [f, ht'v, hlt', ↓reduceDIte]
              have hr1 : idx (t.val + 1 - s) (by omega) =
                  idx ((r + 1) % L) (Nat.mod_lt _ (by omega)) := by
                apply Fin.ext; simp only [idx, r]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hr1, hsucc_prev]
          rw [hft, hft']; exact hstep_wv r hr
      · let r := t.val - s
        have hr : r < L := by omega
        have hft : f t = v (prev (idx r hr)) := by
          simp only [f, hlt, ↓reduceDIte]
        have hft' : f t' = v (idx r hr) := by
          simp only [f, ht'v, show ¬ (t.val + 1 < 2 * s) by omega, ↓reduceDIte]
          have hr1 : idx (t.val + 1 - s) (by omega) =
              idx ((r + 1) % L) (Nat.mod_lt _ (by omega)) := by
            apply Fin.ext; simp only [idx, r]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hr1, hsucc_prev]
        rw [hft, hft']; exact hstep_vv r hr

theorem clawFree_minDeg4_unconditional_hasPower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hclaw : ClawFree G) (hdeg : ∀ v : V, 4 ≤ G.degree v) :
    HasPow2Cycle G := by
  classical
  by_contra hnp
  have hc4 : C4Free G := c4Free_of_not_hasPow2Cycle hnp
  have hTri_ne : Nonempty (Tri G) := by
    obtain ⟨v⟩ := hne
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; have := hdeg v; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    obtain ⟨w, ⟨hvw, huw⟩, _⟩ := clawFree_c4Free_minDeg4_unique_partner hclaw hc4 hdeg hvu
    let S : Finset V := {v, u, w}
    have hScard : S.card = 3 := by
      have h1 : v ≠ u := G.ne_of_adj hvu
      have h2 : v ≠ w := G.ne_of_adj hvw
      have h3 : u ≠ w := G.ne_of_adj huw
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    have hSclq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
      intro a ha b hb hab
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hvu
      · exact hvw
      · exact hvu.symm
      · exact absurd rfl hab
      · exact huw
      · exact hvw.symm
      · exact huw.symm
      · exact absurd rfl hab
    exact ⟨⟨S, hScard, hSclq⟩⟩
  let H := triangleGraph G
  have hHdeg : ∀ T : Tri G, 2 ≤ H.degree T := fun T =>
    le_trans (by decide : 2 ≤ 3) (triangleGraph_minDeg_ge_three hclaw hc4 hdeg T)
  obtain ⟨C⟩ := exists_chordless_cycle_of_minDeg2 H hTri_ne hHdeg
  obtain ⟨k, hk2, hlo, hhi⟩ := pow2_in_double_interval C.len C.hlen
  have hcyc := chordless_triangle_cycle_lifts_interval hclaw hc4 C (2 ^ k - C.len) (by omega)
  have heq : C.len + (2 ^ k - C.len) = 2 ^ k := by omega
  rw [heq] at hcyc
  exact hnp ⟨2 ^ k, ⟨k, hk2, rfl⟩, hcyc⟩

def lineGraph {W : Type*} (H : SimpleGraph W) : SimpleGraph {e : Sym2 W // e ∈ H.edgeSet} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : W, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ => ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem lineGraph_clawFree {W : Type*} (H : SimpleGraph W) : ClawFree (lineGraph H) := by
  intro e a b c ⟨_, va, hva_e, hva_a⟩ ⟨_, vb, hvb_e, hvb_b⟩ ⟨_, vc, hvc_e, hvc_c⟩ hab hbc hac
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ x y =>
      simp only [Sym2.mem_iff] at hva_e hvb_e hvc_e
      rcases hva_e with rfl | rfl <;> rcases hvb_e with rfl | rfl <;> rcases hvc_e with rfl | rfl
      · exact Or.inl ⟨hab, va, hva_a, hvb_b⟩
      · exact Or.inl ⟨hab, va, hva_a, hvb_b⟩
      · exact Or.inr (Or.inr ⟨hac, va, hva_a, hvc_c⟩)
      · exact Or.inr (Or.inl ⟨hbc, vb, hvb_b, hvc_c⟩)
      · exact Or.inr (Or.inl ⟨hbc, vb, hvb_b, hvc_c⟩)
      · exact Or.inr (Or.inr ⟨hac, va, hva_a, hvc_c⟩)
      · exact Or.inl ⟨hab, va, hva_a, hvb_b⟩
      · exact Or.inl ⟨hab, va, hva_a, hvb_b⟩

theorem lineGraph_minDeg3_unconditional_hasPower {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ w : W, 3 ≤ H.degree w) :
    HasPow2Cycle (lineGraph H) := by
  classical
  have hE_ne : Nonempty {e : Sym2 W // e ∈ H.edgeSet} := by
    obtain ⟨w⟩ := hne
    have hpos : 0 < (H.neighborFinset w).card := by
      rw [H.card_neighborFinset_eq_degree]; have := hdeg w; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨s(w, u), (H.mem_edgeSet).mpr ((H.mem_neighborFinset w u).mp hu)⟩⟩
  have hLdeg : ∀ e : {e : Sym2 W // e ∈ H.edgeSet}, 4 ≤ (lineGraph H).degree e := by
    rintro ⟨e_val, he⟩
    induction e_val using Sym2.ind with
    | _ x y =>
        have hxy : H.Adj x y := (H.mem_edgeSet).mp he
        have hne_xy : x ≠ y := H.ne_of_adj hxy
        let Sx : Finset {e : Sym2 W // e ∈ H.edgeSet} :=
          ((H.neighborFinset x).erase y).attach.image fun z =>
            ⟨s(x, z.1), (H.mem_edgeSet).mpr ((H.mem_neighborFinset x z.1).mp (Finset.mem_erase.mp z.2).2)⟩
        let Sy : Finset {e : Sym2 W // e ∈ H.edgeSet} :=
          ((H.neighborFinset y).erase x).attach.image fun z =>
            ⟨s(y, z.1), (H.mem_edgeSet).mpr ((H.mem_neighborFinset y z.1).mp (Finset.mem_erase.mp z.2).2)⟩
        have hSx_card : 2 ≤ Sx.card := by
          have hinj : Function.Injective (fun z : {z // z ∈ (H.neighborFinset x).erase y} =>
              (⟨s(x, z.1), (H.mem_edgeSet).mpr ((H.mem_neighborFinset x z.1).mp (Finset.mem_erase.mp z.2).2)⟩ :
                {e : Sym2 W // e ∈ H.edgeSet})) := by
            intro z₁ z₂ hz
            have heq := congrArg Subtype.val hz
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
            · exact Subtype.ext h
            · exact absurd h1 (H.ne_of_adj ((H.mem_neighborFinset x z₂.1).mp (Finset.mem_erase.mp z₂.2).2))
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
              Finset.card_erase_of_mem ((H.mem_neighborFinset x y).mpr hxy),
              H.card_neighborFinset_eq_degree]
          have := hdeg x; omega
        have hSy_card : 2 ≤ Sy.card := by
          have hinj : Function.Injective (fun z : {z // z ∈ (H.neighborFinset y).erase x} =>
              (⟨s(y, z.1), (H.mem_edgeSet).mpr ((H.mem_neighborFinset y z.1).mp (Finset.mem_erase.mp z.2).2)⟩ :
                {e : Sym2 W // e ∈ H.edgeSet})) := by
            intro z₁ z₂ hz
            have heq := congrArg Subtype.val hz
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
            · exact Subtype.ext h
            · exact absurd h1 (H.ne_of_adj ((H.mem_neighborFinset y z₂.1).mp (Finset.mem_erase.mp z₂.2).2))
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
              Finset.card_erase_of_mem ((H.mem_neighborFinset y x).mpr hxy.symm),
              H.card_neighborFinset_eq_degree]
          have := hdeg y; omega
        have hdisj : Disjoint Sx Sy := by
          rw [Finset.disjoint_left]
          intro e' h1 h2
          obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨z₂, _, h2'⟩ := Finset.mem_image.mp h2
          have heq := congrArg Subtype.val h2'
          rcases Sym2.eq_iff.mp heq with ⟨hxy', _⟩ | ⟨h1', _⟩
          · exact hne_xy hxy'.symm
          · exact (Finset.mem_erase.mp z₁.2).1 h1'.symm
        have hsub : Sx ∪ Sy ⊆ (lineGraph H).neighborFinset ⟨s(x, y), he⟩ := by
          intro e' he'
          rw [(lineGraph H).mem_neighborFinset]
          rcases Finset.mem_union.mp he' with h1 | h2
          · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp h1
            refine ⟨?_, x, Sym2.mem_mk_left x y, Sym2.mem_mk_left x z₁.1⟩
            intro heq
            have h1' := congrArg Subtype.val heq
            rcases Sym2.eq_iff.mp h1' with ⟨_, hyz⟩ | ⟨hxy', _⟩
            · exact (Finset.mem_erase.mp z₁.2).1 hyz.symm
            · exact hne_xy hxy'
          · obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp h2
            refine ⟨?_, y, Sym2.mem_mk_right x y, Sym2.mem_mk_left y z₂.1⟩
            intro heq
            have h1' := congrArg Subtype.val heq
            rcases Sym2.eq_iff.mp h1' with ⟨hxy', _⟩ | ⟨_, hxz⟩
            · exact hne_xy hxy'
            · exact (Finset.mem_erase.mp z₂.2).1 hxz.symm
        rw [← (lineGraph H).card_neighborFinset_eq_degree]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        omega
  exact clawFree_minDeg4_unconditional_hasPower (lineGraph H) hE_ne (lineGraph_clawFree H) hLdeg

end E64Wave10Agent10
