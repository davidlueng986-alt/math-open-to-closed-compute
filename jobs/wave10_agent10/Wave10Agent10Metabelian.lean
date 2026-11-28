import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #64 — Wave 10 Free Agent #10 (`wave10_agent10`)
## Module 1: Complete Unconditional Zero-Girth Closure of ALL 3-Involution Metabelian Cayley Graphs

Main verified results (all-order, finite or infinite, ZERO girth hypothesis):
1. `inv3_no_c3_of_no_c4` — Universal (all groups): no `C_3` without `C_4`.
2. `inv3_no_c5_of_no_c4_c8` — Universal (all groups): no `C_5` without `C_4 ∨ C_8`.
3. `inv3_no_c7_331_of_no_c4` — Universal (all groups): no `(3,3,1)` `C_7` without `C_4`.
4. `inv3_girthGe6_of_no_c4_c8` — Universal (all groups): `{C_4, C_8}`-free implies girth ≥ 6.
5. `inv3_c8_of_cycReduced_len8` — At girth ≥ 6, every cyclically reduced length-8 identity is a simple `C_8`.
6. `inv3_dihedral_len6_c8` — `c = b*a*b*a*b` at girth ≥ 6 forces simple `C_8` (`abcbcbac`).
7. `inv3_central_product_c8` — `c*(a*b)*c = a*b ∧ a*(b*c)*a = b*c` at girth ≥ 6 forces simple `C_8` (`ababcbcb`).
8. `inv3_genDih_unconditional_hasPower` — `(a*b*c)^2 = 1` unconditionally forces `C_4 ∨ C_8 ∨ C_16`.
9. `metabelian_gen_not_in_commutator` — In any metabelian group, `x ∈ commutator G` forces `C_4 ∨ C_8`.
10. `metabelian_w16_eq_one` — Exact commutator identity `W_{a,b;c} = ⁅⁅a,b⁆, ⁅c, a*b⁆⁆ = 1`.
11. `metabelian_three_involution_unconditional_hasPower` — **MASTER THEOREM 1**: EVERY metabelian
    3-involution Cayley graph (finite or infinite, ZERO girth hypothesis) contains `C_4`, `C_8`, or `C_16`.
12. `nilpotent_class3_three_involution_hasPower` — **COROLLARY 1A**: EVERY nilpotent class-≤ 3
    3-involution Cayley graph unconditionally contains `C_4`, `C_8`, or `C_16`.
-/

namespace E64Wave10Agent10

open SimpleGraph
open scoped commutatorElement

/-! ### Core Definitions & Generic Simple-Cycle Builder -/

def IsPow2 (n : ℕ) : Prop := ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

def HasCycleLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L

def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ L : ℕ, IsPow2 L ∧ HasCycleLen G L

theorem hasPow2Cycle_of_c4 {V : Type*} {G : SimpleGraph V} (h : HasCycleLen G 4) :
    HasPow2Cycle G := ⟨4, ⟨2, le_rfl, rfl⟩, h⟩

theorem hasPow2Cycle_of_c8 {V : Type*} {G : SimpleGraph V} (h : HasCycleLen G 8) :
    HasPow2Cycle G := ⟨8, ⟨3, by decide, rfl⟩, h⟩

theorem hasPow2Cycle_of_c16 {V : Type*} {G : SimpleGraph V} (h : HasCycleLen G 16) :
    HasPow2Cycle G := ⟨16, ⟨4, by decide, rfl⟩, h⟩

def walkOfNat {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (k i : ℕ), (∀ j, i ≤ j → j < i + k → G.Adj (f j) (f (j + 1))) →
      G.Walk (f i) (f (i + k))
  | 0, _, _ => Walk.nil
  | k + 1, i, hadj =>
      Walk.cons (hadj i le_rfl (by omega))
        ((walkOfNat f k (i + 1) (fun j h1 h2 => hadj j (by omega) (by omega))).copy rfl
          (congrArg f (by omega)))

lemma walkOfNat_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (k i : ℕ) (hadj : ∀ j, i ≤ j → j < i + k → G.Adj (f j) (f (j + 1))),
      (walkOfNat f k i hadj).length = k
  | 0, _, _ => rfl
  | k + 1, i, hadj => by
      simp only [walkOfNat, Walk.length_cons, Walk.length_copy]
      rw [walkOfNat_length]

lemma walkOfNat_support {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (k i : ℕ) (hadj : ∀ j, i ≤ j → j < i + k → G.Adj (f j) (f (j + 1))),
      (walkOfNat f k i hadj).support = (List.range (k + 1)).map (fun t => f (i + t))
  | 0, _, _ => by rfl
  | k + 1, i, hadj => by
      simp only [walkOfNat, Walk.support_cons, Walk.support_copy]
      rw [walkOfNat_support]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp [Nat.add_assoc, Nat.add_comm 1 t]

lemma walkOfNat_edges {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (k i : ℕ) (hadj : ∀ j, i ≤ j → j < i + k → G.Adj (f j) (f (j + 1))),
      (walkOfNat f k i hadj).edges = (List.range k).map (fun t => s(f (i + t), f (i + t + 1)))
  | 0, _, _ => by rfl
  | k + 1, i, hadj => by
      simp only [walkOfNat, Walk.edges_cons, Walk.edges_copy]
      rw [walkOfNat_edges]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp [Nat.add_assoc, Nat.add_comm 1 t]

theorem hasCycleLen_of_fin {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    HasCycleLen G L := by
  let g : ℕ → V := fun j => f ⟨j % L, Nat.mod_lt _ (by omega)⟩
  have hg_adj : ∀ j, 0 ≤ j → j < 0 + L → G.Adj (g j) (g (j + 1)) := by
    intro j _ _
    have h1 := hadj ⟨j % L, Nat.mod_lt _ (by omega)⟩
    have hmod : (j % L + 1) % L = (j + 1) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [g, hmod] using h1
  let w0 : G.Walk (g 0) (g (0 + L)) := walkOfNat g L 0 hg_adj
  have h0L : g (0 + L) = g 0 := by simp [g]
  let p : G.Walk (g 0) (g 0) := w0.copy rfl h0L
  have hlen : p.length = L := by simp [p, w0, walkOfNat_length]
  have hsup : p.support = (List.range (L + 1)).map g := by
    simp [p, w0, walkOfNat_support]
  have hedges : p.edges = (List.range L).map (fun t => s(g t, g (t + 1))) := by
    simp [p, w0, walkOfNat_edges]
  have htail : p.support.tail = (List.range L).map (fun t => g (t + 1)) := by
    rw [hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]; rfl
  have htail_nodup : p.support.tail.Nodup := by
    rw [htail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    have hfin := hinj hab
    simp only [Fin.mk.injEq] at hfin
    by_cases ha' : a + 1 = L <;> by_cases hb' : b + 1 = L
    · omega
    · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hfin; omega
    · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hfin; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hfin; omega
  have hne_nil : p ≠ Walk.nil := by
    intro hnil; rw [hnil, Walk.length_nil] at hlen; omega
  have hedges_nodup : p.edges.Nodup := by
    rw [hedges, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := hinj h1
      simp only [Fin.mk.injEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
      exact this
    · have hm1 := hinj h1
      have hm2 := hinj h2
      simp only [Fin.mk.injEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm1 hm2
      by_cases hi1 : i + 1 = L <;> by_cases hj1 : j + 1 = L
      · omega
      · rw [hi1, Nat.mod_self] at hm2; rw [Nat.mod_eq_of_lt (by omega)] at hm1; omega
      · rw [hj1, Nat.mod_self] at hm1; rw [Nat.mod_eq_of_lt (by omega)] at hm2; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hm1 hm2; omega
  refine ⟨g 0, p, ?_, hlen⟩
  rw [Walk.isCycle_def]
  exact ⟨⟨hedges_nodup⟩, hne_nil, htail_nodup⟩

/-! ### 3-Involution Cayley Graph & Word-to-Cycle Engine -/

def cayley3Inv {G : Type*} [Group G] (a b c : G)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (y = x * a ∨ y = x * b ∨ y = x * c)
  symm := ⟨fun x y ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with rfl | rfl | rfl
    · exact Or.inl (by rw [mul_assoc, ha, mul_one])
    · exact Or.inr (Or.inl (by rw [mul_assoc, hb, mul_one]))
    · exact Or.inr (Or.inr (by rw [mul_assoc, hc, mul_one]))⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

def wordProd {G : Type*} [Group G] : List G → G
  | [] => 1
  | x :: xs => x * wordProd xs

lemma wordProd_append {G : Type*} [Group G] (l₁ l₂ : List G) :
    wordProd (l₁ ++ l₂) = wordProd l₁ * wordProd l₂ := by
  induction l₁ with
  | nil => simp [wordProd]
  | cons x xs ih => simp [wordProd, ih, mul_assoc]

lemma wordProd_take_mul_drop {G : Type*} [Group G] (w : List G) (i j : ℕ) (hij : i ≤ j) :
    wordProd (w.take i) * wordProd ((w.drop i).take (j - i)) = wordProd (w.take j) := by
  rw [← wordProd_append]
  congr 1
  have h1 := List.take_add (l := w) (i := i) (j := j - i)
  rw [Nat.add_sub_of_le hij] at h1
  exact h1.symm

theorem cayley3Inv_cycle_of_word {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (w : List G) (hL : 3 ≤ w.length)
    (hmem : ∀ g ∈ w, g = a ∨ g = b ∨ g = c)
    (hprod : wordProd w = 1)
    (hsub : ∀ i j : ℕ, i < j → j < w.length → wordProd ((w.drop i).take (j - i)) ≠ 1)
    (hstep : ∀ g ∈ w, g ≠ 1) :
    HasCycleLen (cayley3Inv a b c ha hb hc) w.length := by
  let f : Fin w.length → G := fun i => wordProd (w.take i.val)
  refine hasCycleLen_of_fin hL f ?_ ?_
  · intro i j hij
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt with h | h
    · have hmul := wordProd_take_mul_drop w i.val j.val (le_of_lt h)
      have heq : wordProd (w.take i.val) = wordProd (w.take j.val) := hij
      rw [← heq] at hmul
      exact hsub i.val j.val h j.isLt (by simpa using hmul)
    · have hmul := wordProd_take_mul_drop w j.val i.val (le_of_lt h)
      have heq : wordProd (w.take j.val) = wordProd (w.take i.val) := hij.symm
      rw [← heq] at hmul
      exact hsub j.val i.val h i.isLt (by simpa using hmul)
  · intro i
    have hi : i.val < w.length := i.isLt
    let g := w[i.val]
    have hg_mem : g ∈ w := List.getElem_mem hi
    have hnext : f ⟨(i.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩ = f i * g := by
      by_cases hlast : i.val + 1 = w.length
      · have hmod : (i.val + 1) % w.length = 0 := by rw [hlast, Nat.mod_self]
        have htake : w.take (i.val + 1) = w := by rw [hlast, List.take_length]
        have h1 : wordProd (w.take i.val) * g = wordProd (w.take (i.val + 1)) := by
          rw [List.take_succ_eq_append_getElem hi, wordProd_append]; simp [wordProd, g]
        simp only [f, hmod, List.take_zero, wordProd]
        rw [h1, htake, hprod]
      · have hlt : i.val + 1 < w.length := by omega
        have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [f, hmod]
        rw [List.take_succ_eq_append_getElem hi, wordProd_append]; simp [wordProd, g]
    rw [hnext]
    refine ⟨fun h => hstep g hg_mem (by simpa using h.symm),
      by rcases hmem g hg_mem with rfl | rfl | rfl <;> simp⟩

lemma cayley3Inv_swap_bc {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) {L : ℕ}
    (h : HasCycleLen (cayley3Inv a c b ha hc hb) L) :
    HasCycleLen (cayley3Inv a b c ha hb hc) L := by
  have heq : cayley3Inv a c b ha hc hb = cayley3Inv a b c ha hb hc := by
    ext x y; simp only [cayley3Inv]; tauto
  exact heq ▸ h

lemma cayley3Inv_swap_ab {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) {L : ℕ}
    (h : HasCycleLen (cayley3Inv b a c hb ha hc) L) :
    HasCycleLen (cayley3Inv a b c ha hb hc) L := by
  have heq : cayley3Inv b a c hb ha hc = cayley3Inv a b c ha hb hc := by
    ext x y; simp only [cayley3Inv]; tauto
  exact heq ▸ h

lemma cayley3Inv_rot {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) {L : ℕ}
    (h : HasCycleLen (cayley3Inv b c a hb hc ha) L) :
    HasCycleLen (cayley3Inv a b c ha hb hc) L := by
  have heq : cayley3Inv b c a hb hc ha = cayley3Inv a b c ha hb hc := by
    ext x y; simp only [cayley3Inv]; tauto
  exact heq ▸ h

theorem inv3_c4_of_comm {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (hcomm : a * b * a * b = 1) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 4 := by
  have hab1 : a * b ≠ 1 := by
    intro h; apply hab
    calc a = a * (b * b) := by rw [hb, mul_one]
      _ = (a * b) * b := (mul_assoc _ _ _).symm
      _ = b := by rw [h, one_mul]
  have hba1 : b * a ≠ 1 := by
    intro h; apply hab
    calc a = (b * b) * a := by rw [hb, one_mul]
      _ = b * (b * a) := mul_assoc _ _ _
      _ = b := by rw [h, mul_one]
  refine cayley3Inv_cycle_of_word ha hb hc [a, b, a, b] (by simp) ?_ ?_ ?_ ?_
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> tauto
  · simp [wordProd, ← mul_assoc, hcomm]
  · intro i j hij hj
    simp only [List.length_cons, List.length_nil] at hj
    have hi : i < 4 := by omega
    interval_cases i <;> interval_cases j <;>
      simp only [List.drop, List.take, wordProd, mul_one, ← mul_assoc]
    · exact ha1
    · exact hab1
    · intro h
      have : b = 1 := by
        calc b = (a * a) * b * (a * a) := by rw [ha, one_mul, mul_one]
          _ = a * (a * b * a) * a := by group
          _ = 1 := by rw [h, mul_one, ha]
      exact hb1 this
    · exact hb1
    · exact hba1
    · exact ha1
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption

/-- **Universal 3-Involution Theorem A (No `C_3` without `C_4`)**. -/
theorem inv3_no_c3_of_no_c4 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (h3 : a * b * c = 1) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 4 := by
  have hcab : c = b * a := by
    calc c = (b * a) * (a * b * c) := by
            have : (b * a) * (a * b * c) = b * (a * a) * b * c := by group
            rw [this, ha, mul_one, hb, one_mul]
      _ = b * a := by rw [h3, mul_one]
  have hcomm : a * b * a * b = 1 := by
    have h1 : (b * a) * (b * a) = 1 := by rw [← hcab, hc]
    calc a * b * a * b = a * ((b * a) * (b * a)) * a := by
            have : a * (b * a * (b * a)) * a = a * b * a * b * (a * a) := by group
            rw [this, ha, mul_one]
      _ = 1 := by rw [h1, mul_one, ha]
  exact inv3_c4_of_comm ha hb hc ha1 hb1 hab hcomm

theorem inv3_c4_or_c8_of_ord4 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (h8 : (a * b) ^ 4 = 1) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 4 ∨
    HasCycleLen (cayley3Inv a b c ha hb hc) 8 := by
  by_cases h4 : a * b * a * b = 1
  · exact Or.inl (inv3_c4_of_comm ha hb hc ha1 hb1 hab h4)
  · right
    have hab1 : a * b ≠ 1 := by
      intro h; apply h4
      calc a * b * a * b = (a * b) * (a * b) := by group
        _ = 1 := by rw [h, one_mul]
    have hba1 : b * a ≠ 1 := by
      intro h; apply hab1
      calc a * b = a * (b * a) * a := by
              have : a * (b * a) * a = a * b * (a * a) := by group
              rw [this, ha, mul_one]
        _ = 1 := by rw [h, mul_one, ha]
    have haba : a * b * a ≠ 1 := by
      intro h; apply hb1
      calc b = (a * a) * b * (a * a) := by rw [ha, one_mul, mul_one]
        _ = a * (a * b * a) * a := by group
        _ = 1 := by rw [h, mul_one, ha]
    have hbab : b * a * b ≠ 1 := by
      intro h; apply ha1
      calc a = (b * b) * a * (b * b) := by rw [hb, one_mul, mul_one]
        _ = b * (b * a * b) * b := by group
        _ = 1 := by rw [h, mul_one, hb]
    have hbaba : b * a * b * a ≠ 1 := by
      intro h; apply h4
      calc a * b * a * b = a * (b * a * b * a) * a := by
              have : a * (b * a * b * a) * a = a * b * a * b * (a * a) := by group
              rw [this, ha, mul_one]
        _ = 1 := by rw [h, mul_one, ha]
    have h8' : a * b * a * b * a * b * a * b = 1 := by
      have : (a * b) ^ 4 = a * b * a * b * a * b * a * b := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [← this]; exact h8
    have h5a : a * b * a * b * a ≠ 1 := by
      intro h; apply hbab
      have hmul : (a * b * a * b * a) * (b * a * b) = 1 := by simpa [mul_assoc] using h8'
      rw [h, one_mul] at hmul; exact hmul
    have h5b : b * a * b * a * b ≠ 1 := by
      intro h; apply haba
      have hmul : (a * b * a) * (b * a * b * a * b) = 1 := by simpa [mul_assoc] using h8'
      rw [h, mul_one] at hmul; exact hmul
    have h6a : a * b * a * b * a * b ≠ 1 := by
      intro h; apply hab1
      have hmul : (a * b * a * b * a * b) * (a * b) = 1 := by simpa [mul_assoc] using h8'
      rw [h, one_mul] at hmul; exact hmul
    have h6b : b * a * b * a * b * a ≠ 1 := by
      intro h; apply hab1
      have hmul : a * (b * a * b * a * b * a) * b = 1 := by
        have : a * (b * a * b * a * b * a) * b = a * b * a * b * a * b * a * b := by group
        rw [this, h8']
      rw [h, mul_one] at hmul; exact hmul
    have h7a : a * b * a * b * a * b * a ≠ 1 := by
      intro h; apply hb1
      have hmul : (a * b * a * b * a * b * a) * b = 1 := by simpa [mul_assoc] using h8'
      rw [h, one_mul] at hmul; exact hmul
    have h7b : b * a * b * a * b * a * b ≠ 1 := by
      intro h; apply ha1
      have hmul : a * (b * a * b * a * b * a * b) = 1 := by simpa [mul_assoc] using h8'
      rw [h, mul_one] at hmul; exact hmul
    refine cayley3Inv_cycle_of_word ha hb hc [a, b, a, b, a, b, a, b] (by simp) ?_ ?_ ?_ ?_
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · simp only [wordProd, mul_one, ← mul_assoc]; exact h8'
    · intro i j hij hj
      simp only [List.length_cons, List.length_nil] at hj
      have hi : i < 8 := by omega
      interval_cases i <;> interval_cases j <;>
        simp only [List.drop, List.take, wordProd, mul_one, ← mul_assoc] <;>
        assumption
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **Universal 3-Involution Theorem B (No `C_5` without `C_4 ∨ C_8`)**. -/
theorem inv3_no_c5_of_no_c4_c8 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (h5 : c * a * b * a * b = 1) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 4 ∨
    HasCycleLen (cayley3Inv a b c ha hb hc) 8 := by
  have hc_eq : c = b * a * b * a := by
    have h1 : c * (a * b * a * b) = 1 := by simpa [mul_assoc] using h5
    have hinv : (a * b * a * b) * (b * a * b * a) = 1 := by
      have : a * b * a * b * (b * a * b * a) = a * b * a * (b * b) * a * b * a := by group
      rw [this, hb, mul_one]
      have : a * b * a * a * b * a = a * b * (a * a) * b * a := by group
      rw [this, ha, mul_one]
      have : a * b * b * a = a * (b * b) * a := by group
      rw [this, hb, mul_one, ha]
    calc c = c * ((a * b * a * b) * (b * a * b * a)) := by rw [hinv, mul_one]
      _ = (c * (a * b * a * b)) * (b * a * b * a) := by group
      _ = b * a * b * a := by rw [h1, one_mul]
  have hord4 : (a * b) ^ 4 = 1 := by
    have hba4 : (b * a * b * a) * (b * a * b * a) = 1 := by rw [← hc_eq, hc]
    have h1 : a * ((b * a * b * a) * (b * a * b * a)) * a = 1 := by rw [hba4, mul_one, ha]
    have h2 : (a * b) ^ 4 = a * ((b * a * b * a) * (b * a * b * a)) * a := by
      simp only [pow_succ, pow_zero, one_mul]
      calc a * b * (a * b) * (a * b) * (a * b)
          = a * b * a * b * a * b * a * b * (a * a) := by rw [ha, mul_one]; group
        _ = a * ((b * a * b * a) * (b * a * b * a)) * a := by group
    rw [h2, h1]
  exact inv3_c4_or_c8_of_ord4 ha hb hc ha1 hb1 hab hord4

/-- **Universal 3-Involution Theorem C (No `(3, 3, 1)` `C_7` without `C_4`)**. -/
theorem inv3_no_c7_331_of_no_c4 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hc1 : c ≠ 1) (hac : a ≠ c)
    (h7 : c * a * b * a * b * a * b = 1) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 4 := by
  have hc_eq : c = b * a * b * a * b * a := by
    have h1 : c * (a * b * a * b * a * b) = 1 := by simpa [mul_assoc] using h7
    have hinv : (a * b * a * b * a * b) * (b * a * b * a * b * a) = 1 := by
      have : a * b * a * b * a * b * (b * a * b * a * b * a) =
          a * b * a * b * a * (b * b) * a * b * a * b * a := by group
      rw [this, hb, mul_one]
      have : a * b * a * b * a * a * b * a * b * a =
          a * b * a * b * (a * a) * b * a * b * a := by group
      rw [this, ha, mul_one]
      have : a * b * a * b * b * a * b * a = a * b * a * (b * b) * a * b * a := by group
      rw [this, hb, mul_one]
      have : a * b * a * a * b * a = a * b * (a * a) * b * a := by group
      rw [this, ha, mul_one]
      have : a * b * b * a = a * (b * b) * a := by group
      rw [this, hb, mul_one, ha]
    calc c = c * ((a * b * a * b * a * b) * (b * a * b * a * b * a)) := by rw [hinv, mul_one]
      _ = (c * (a * b * a * b * a * b)) * (b * a * b * a * b * a) := by group
      _ = b * a * b * a * b * a := by rw [h1, one_mul]
  have hcomm : a * c * a * c = 1 := by
    have hac_eq : a * c * a = a * b * a * b * a * b := by
      rw [hc_eq]
      have : a * (b * a * b * a * b * a) * a = a * b * a * b * a * b * (a * a) := by group
      rw [this, ha, mul_one]
    have hleft : c * (a * b * a * b * a * b) = 1 := by simpa [mul_assoc] using h7
    calc a * c * a * c = (a * b * a * b * a * b) * c := by rw [hac_eq]
      _ = c * (c * (a * b * a * b * a * b)) * c := by
            have : c * (c * (a * b * a * b * a * b)) * c =
                (c * c) * (a * b * a * b * a * b) * c := by group
            rw [this, hc, one_mul]
      _ = 1 := by rw [hleft, mul_one, hc]
  exact cayley3Inv_swap_bc ha hb hc (inv3_c4_of_comm ha hc hb ha1 hc1 hac hcomm)

/-! ### Reduced Words, Girth-≥ 6 Forcing, and Cyclically Reduced `C_8` / `C_16` Engine -/

def Reduced3Inv {G : Type*} (a b c : G) : List G → Prop
  | [] => True
  | [x] => x = a ∨ x = b ∨ x = c
  | x :: y :: rest => (x = a ∨ x = b ∨ x = c) ∧ x ≠ y ∧ Reduced3Inv a b c (y :: rest)

def GirthGe6 {G : Type*} [Group G] (a b c : G) : Prop :=
  ∀ w : List G, 1 ≤ w.length → w.length ≤ 5 → Reduced3Inv a b c w → wordProd w ≠ 1

lemma reduced3Inv_mem {G : Type*} {a b c : G} :
    ∀ {u : List G}, Reduced3Inv a b c u → ∀ g ∈ u, g = a ∨ g = b ∨ g = c
  | [], _, _, hg => by cases hg
  | [_], hu, _, hg => by simp only [List.mem_singleton] at hg; subst hg; exact hu
  | _ :: _ :: _, hu, _, hg => by
      rw [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hu.1
      · exact reduced3Inv_mem hu.2.2 _ hg

lemma reduced3Inv_drop {G : Type*} {a b c : G} (u : List G) (i : ℕ)
    (hu : Reduced3Inv a b c u) : Reduced3Inv a b c (u.drop i) := by
  induction i generalizing u with
  | zero => simpa using hu
  | succ i ih =>
      cases u with
      | nil => simp [Reduced3Inv]
      | cons _ xs =>
          cases xs with
          | nil => simp [Reduced3Inv]
          | cons y ys => simpa using ih (y :: ys) hu.2.2

lemma reduced3Inv_take {G : Type*} {a b c : G} (u : List G) (k : ℕ)
    (hu : Reduced3Inv a b c u) : Reduced3Inv a b c (u.take k) := by
  induction k generalizing u with
  | zero => simp [Reduced3Inv]
  | succ k ih =>
      cases u with
      | nil => simp [Reduced3Inv]
      | cons _ xs =>
          cases k with
          | zero =>
              simp only [List.take, Reduced3Inv]
              cases xs with
              | nil => exact hu
              | cons _ _ => exact hu.1
          | succ _ =>
              cases xs with
              | nil => simpa [List.take, Reduced3Inv] using hu
              | cons y ys =>
                  simp only [List.take, Reduced3Inv]
                  exact ⟨hu.1, hu.2.1, ih (y :: ys) hu.2.2⟩

lemma reduced3Inv_append {G : Type*} {a b c : G} {u v : List G}
    (hu : Reduced3Inv a b c u) (hv : Reduced3Inv a b c v)
    (hjoin : ∀ x y, u.getLast? = some x → v.head? = some y → x ≠ y) :
    Reduced3Inv a b c (u ++ v) := by
  induction u with
  | nil => simpa using hv
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases v with
          | nil => simpa using hu
          | cons y ys =>
              simp only [List.cons_append, List.nil_append, Reduced3Inv]
              exact ⟨hu, hjoin x y rfl rfl, hv⟩
      | cons x2 xs2 =>
          simp only [List.cons_append, Reduced3Inv] at hu ⊢
          refine ⟨hu.1, hu.2.1, ih hu.2.2 ?_⟩
          intro z y hz hy
          exact hjoin z y (by simpa using hz) hy

set_option maxHeartbeats 400000 in
/-- **Universal Girth-≥ 6 Theorem**. -/
theorem inv3_girthGe6_of_no_c4_c8 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hno4 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 4)
    (hno8 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 8) :
    GirthGe6 a b c := by
  have h2 : ∀ x y : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → x ≠ y → x * y ≠ 1 := by
    intro x y hx hy hxy hmul
    have hxsq : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
    apply hxy
    calc x = x * 1 := (mul_one x).symm
      _ = x * (x * y) := by rw [hmul]
      _ = (x * x) * y := (mul_assoc x x y).symm
      _ = y := by rw [hxsq, one_mul]
  have h3_abc : a * b * c ≠ 1 := fun h => hno4 (inv3_no_c3_of_no_c4 ha hb hc ha1 hb1 hab h)
  have h3_acb : a * c * b ≠ 1 := fun h =>
    hno4 (cayley3Inv_swap_bc ha hb hc (inv3_no_c3_of_no_c4 ha hc hb ha1 hc1 hac h))
  have h3_bac : b * a * c ≠ 1 := fun h =>
    hno4 (cayley3Inv_swap_ab ha hb hc (inv3_no_c3_of_no_c4 hb ha hc hb1 ha1 hab.symm h))
  have h3_bca : b * c * a ≠ 1 := fun h =>
    hno4 (cayley3Inv_rot ha hb hc (inv3_no_c3_of_no_c4 hb hc ha hb1 hc1 hbc h))
  have h3_cab : c * a * b ≠ 1 := fun h =>
    hno4 (cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha
      (inv3_no_c3_of_no_c4 hc ha hb hc1 ha1 hac.symm h)))
  have h3_cba : c * b * a ≠ 1 := fun h =>
    hno4 (cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha
      (cayley3Inv_swap_bc hc ha hb (inv3_no_c3_of_no_c4 hc hb ha hc1 hb1 hbc.symm h))))
  have h3 : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (z = a ∨ z = b ∨ z = c) → x ≠ y → y ≠ z → x * y * z ≠ 1 := by
    intro x y z hx hy hz hxy hyz hmul
    by_cases hxz : x = z
    · subst hxz
      have hxsq : x * x = 1 := by rcases hx with rfl | rfl | rfl <;> assumption
      have hy1 : y = 1 := by
        calc y = (x * x) * y * (x * x) := by rw [hxsq, one_mul, mul_one]
          _ = x * (x * y * x) * x := by group
          _ = 1 := by rw [hmul, mul_one, hxsq]
      rcases hy with rfl | rfl | rfl <;> exact absurd hy1 (by assumption)
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl
      all_goals first | exact hxy rfl | exact hyz rfl | exact hxz rfl | exact h3_abc hmul | exact h3_acb hmul | exact h3_bac hmul | exact h3_bca hmul | exact h3_cab hmul | exact h3_cba hmul
  have h4 : ∀ w1 w2 w3 w4 : G,
      (w1 = a ∨ w1 = b ∨ w1 = c) → (w2 = a ∨ w2 = b ∨ w2 = c) →
      (w3 = a ∨ w3 = b ∨ w3 = c) → (w4 = a ∨ w4 = b ∨ w4 = c) →
      w1 ≠ w2 → w2 ≠ w3 → w3 ≠ w4 → w1 * w2 * w3 * w4 ≠ 1 := by
    intro w1 w2 w3 w4 h1' h2' h3' h4' h12 h23 h34 hmul
    by_cases h14 : w1 = w4
    · subst h14
      have hw1sq : w1 * w1 = 1 := by rcases h1' with rfl | rfl | rfl <;> assumption
      have h23_1 : w2 * w3 = 1 := by
        calc w2 * w3 = (w1 * w1) * (w2 * w3) * (w1 * w1) := by rw [hw1sq, one_mul, mul_one]
          _ = w1 * (w1 * w2 * w3 * w1) * w1 := by group
          _ = 1 := by rw [hmul, mul_one, hw1sq]
      exact h2 w2 w3 h2' h3' h23 h23_1
    · apply hno4
      refine cayley3Inv_cycle_of_word ha hb hc [w1, w2, w3, w4] (by simp) ?_ ?_ ?_ ?_
      · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> assumption
      · simp only [wordProd, mul_one, ← mul_assoc]; exact hmul
      · intro i j hij hj
        simp only [List.length_cons, List.length_nil] at hj
        have hi : i < 4 := by omega
        interval_cases i <;> interval_cases j <;>
          simp only [List.drop, List.take, wordProd, mul_one, ← mul_assoc]
        · rcases h1' with rfl | rfl | rfl <;> assumption
        · exact h2 w1 w2 h1' h2' h12
        · exact h3 w1 w2 w3 h1' h2' h3' h12 h23
        · rcases h2' with rfl | rfl | rfl <;> assumption
        · exact h2 w2 w3 h2' h3' h23
        · rcases h3' with rfl | rfl | rfl <;> assumption
      · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rcases h1' with rfl | rfl | rfl <;> assumption
        · rcases h2' with rfl | rfl | rfl <;> assumption
        · rcases h3' with rfl | rfl | rfl <;> assumption
        · rcases h4' with rfl | rfl | rfl <;> assumption
  have h5_pat : ∀ x y z : G,
      (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) →
      x ≠ y → x ≠ z → y ≠ z → x * y * z * y * z ≠ 1 := by
    intro x y z hx hy hz hxy hxz hyz hmul
    have hor : HasCycleLen (cayley3Inv a b c ha hb hc) 4 ∨
        HasCycleLen (cayley3Inv a b c ha hb hc) 8 := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz | skip
      · rcases inv3_no_c5_of_no_c4_c8 hb hc ha hb1 hc1 hbc hmul with h | h
        · exact Or.inl (cayley3Inv_rot ha hb hc h)
        · exact Or.inr (cayley3Inv_rot ha hb hc h)
      · rcases inv3_no_c5_of_no_c4_c8 hc hb ha hc1 hb1 hbc.symm hmul with h | h
        · exact Or.inl (cayley3Inv_rot ha hb hc (cayley3Inv_swap_ab hb hc ha h))
        · exact Or.inr (cayley3Inv_rot ha hb hc (cayley3Inv_swap_ab hb hc ha h))
      · rcases inv3_no_c5_of_no_c4_c8 ha hc hb ha1 hc1 hac hmul with h | h
        · exact Or.inl (cayley3Inv_swap_bc ha hb hc h)
        · exact Or.inr (cayley3Inv_swap_bc ha hb hc h)
      · rcases inv3_no_c5_of_no_c4_c8 hc ha hb hc1 ha1 hac.symm hmul with h | h
        · exact Or.inl (cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha h))
        · exact Or.inr (cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha h))
      · exact inv3_no_c5_of_no_c4_c8 ha hb hc ha1 hb1 hab hmul
      · rcases inv3_no_c5_of_no_c4_c8 hb ha hc hb1 ha1 hab.symm hmul with h | h
        · exact Or.inl (cayley3Inv_swap_ab ha hb hc h)
        · exact Or.inr (cayley3Inv_swap_ab ha hb hc h)
    rcases hor with h | h
    · exact hno4 h
    · exact hno8 h
  intro w hw1 hw5 hred
  match w with
  | [] => simp at hw1
  | [x] =>
      simp only [wordProd, mul_one]
      rcases hred with rfl | rfl | rfl <;> assumption
  | [x, y] =>
      simp only [wordProd, mul_one]
      exact h2 x y hred.1 hred.2.2 hred.2.1
  | [x, y, z] =>
      simp only [wordProd, mul_one, ← mul_assoc]
      exact h3 x y z hred.1 hred.2.2.1 hred.2.2.2.2 hred.2.1 hred.2.2.2.1
  | [w1, w2, w3, w4] =>
      simp only [wordProd, mul_one, ← mul_assoc]
      exact h4 w1 w2 w3 w4 hred.1 hred.2.2.1 hred.2.2.2.2.1 hred.2.2.2.2.2.2
        hred.2.1 hred.2.2.2.1 hred.2.2.2.2.2.1
  | [w1, w2, w3, w4, w5] =>
      simp only [wordProd, mul_one, ← mul_assoc]
      intro hmul
      have hm1 := hred.1; have h12 := hred.2.1
      have hm2 := hred.2.2.1; have h23 := hred.2.2.2.1
      have hm3 := hred.2.2.2.2.1; have h34 := hred.2.2.2.2.2.1
      have hm4 := hred.2.2.2.2.2.2.1; have h45 := hred.2.2.2.2.2.2.2.1
      have hm5 := hred.2.2.2.2.2.2.2.2
      by_cases h15 : w1 = w5
      · subst h15
        have hw1sq : w1 * w1 = 1 := by rcases hm1 with rfl | rfl | rfl <;> assumption
        have h3' : w2 * w3 * w4 = 1 := by
          calc w2 * w3 * w4 = (w1 * w1) * (w2 * w3 * w4) * (w1 * w1) := by rw [hw1sq, one_mul, mul_one]
            _ = w1 * (w1 * w2 * w3 * w4 * w1) * w1 := by group
            _ = 1 := by rw [hmul, mul_one, hw1sq]
        exact h3 w2 w3 w4 hm2 hm3 hm4 h23 h34 h3'
      · have hrot5 : ∀ u1 u2 u3 u4 u5 : G, u1 * u1 = 1 →
            u1 * u2 * u3 * u4 * u5 = 1 → u2 * u3 * u4 * u5 * u1 = 1 := by
          intro u1 u2 u3 u4 u5 hu1 h
          calc u2 * u3 * u4 * u5 * u1 = u1 * (u1 * u2 * u3 * u4 * u5) * u1 := by
                  have : u1 * (u1 * u2 * u3 * u4 * u5) * u1 =
                      (u1 * u1) * u2 * u3 * u4 * u5 * u1 := by group
                  rw [this, hu1, one_mul]
            _ = 1 := by rw [h, mul_one, hu1]
        have h5_abc : a * b * c * b * c ≠ 1 := h5_pat a b c (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hab hac hbc
        have h5_acb : a * c * b * c * b ≠ 1 := h5_pat a c b (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hac hab hbc.symm
        have h5_bac : b * a * c * a * c ≠ 1 := h5_pat b a c (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) hab.symm hbc hac
        have h5_bca : b * c * a * c * a ≠ 1 := h5_pat b c a (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) hbc hab.symm hac.symm
        have h5_cab : c * a * b * a * b ≠ 1 := h5_pat c a b (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) hac.symm hbc.symm hab
        have h5_cba : c * b * a * b * a ≠ 1 := h5_pat c b a (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) hbc.symm hac.symm hab.symm
        rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;>
          first | exact h12 rfl | skip <;>
          rcases hm3 with rfl | rfl | rfl <;> first | exact h23 rfl | skip <;>
          rcases hm4 with rfl | rfl | rfl <;> first | exact h34 rfl | skip <;>
          rcases hm5 with rfl | rfl | rfl <;>
          first | exact h45 rfl | exact h15 rfl | skip
        all_goals
          first
          | exact h5_abc hmul | exact h5_acb hmul | exact h5_bac hmul
          | exact h5_bca hmul | exact h5_cab hmul | exact h5_cba hmul
          | (have h1 := hrot5 _ _ _ _ _ (by assumption) hmul;
             first | exact h5_abc h1 | exact h5_acb h1 | exact h5_bac h1
                   | exact h5_bca h1 | exact h5_cab h1 | exact h5_cba h1)
          | (have h2 := hrot5 _ _ _ _ _ (by assumption) (hrot5 _ _ _ _ _ (by assumption) hmul);
             first | exact h5_abc h2 | exact h5_acb h2 | exact h5_bac h2
                   | exact h5_bca h2 | exact h5_cab h2 | exact h5_cba h2)
          | (have h3 := hrot5 _ _ _ _ _ (by assumption) (hrot5 _ _ _ _ _ (by assumption) (hrot5 _ _ _ _ _ (by assumption) hmul));
             first | exact h5_abc h3 | exact h5_acb h3 | exact h5_bac h3
                   | exact h5_bca h3 | exact h5_cab h3 | exact h5_cba h3)
          | (have h4 := hrot5 _ _ _ _ _ (by assumption) (hrot5 _ _ _ _ _ (by assumption) (hrot5 _ _ _ _ _ (by assumption) (hrot5 _ _ _ _ _ (by assumption) hmul)));
             first | exact h5_abc h4 | exact h5_acb h4 | exact h5_bac h4
                   | exact h5_bca h4 | exact h5_cab h4 | exact h5_cba h4)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hw5; omega

/-- At `GirthGe6 a b c`, EVERY cyclically reduced length-8 word with `wordProd w = 1`
is automatically a simple `C_8`. -/
theorem inv3_c8_of_cycReduced_len8 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hg6 : GirthGe6 a b c)
    (w : List G) (hlen : w.length = 8) (hred : Reduced3Inv a b c w)
    (hcyc : ∀ x y, w.getLast? = some x → w.head? = some y → x ≠ y)
    (hprod : wordProd w = 1) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 8 := by
  have hmem := reduced3Inv_mem hred
  have hsub : ∀ i j : ℕ, i < j → j < w.length → wordProd ((w.drop i).take (j - i)) ≠ 1 := by
    intro i j hij hj
    by_cases hle5 : j - i ≤ 5
    · refine hg6 ((w.drop i).take (j - i)) ?_ ?_ (reduced3Inv_take _ _ (reduced3Inv_drop w i hred))
      · rw [List.length_take, List.length_drop]; omega
      · rw [List.length_take, List.length_drop]; omega
    · intro h1
      have hsplit : w = w.take i ++ (w.drop i).take (j - i) ++ w.drop j := by
        have h1' := List.take_add (l := w) (i := i) (j := j - i)
        rw [Nat.add_sub_of_le (le_of_lt hij)] at h1'
        rw [← h1', List.take_append_drop]
      have hprod' : wordProd (w.take i) * wordProd (w.drop j) = 1 := by
        have hp := congrArg wordProd hsplit
        rw [hprod, wordProd_append, wordProd_append, h1, mul_one] at hp
        exact hp.symm
      have hcomp_prod : wordProd (w.drop j ++ w.take i) = 1 := by
        rw [wordProd_append]
        have := congrArg (fun z => (wordProd (w.take i))⁻¹ * z * wordProd (w.take i)) hprod'
        simpa [mul_assoc] using this
      have hcomp_red : Reduced3Inv a b c (w.drop j ++ w.take i) := by
        refine reduced3Inv_append (reduced3Inv_drop w j hred) (reduced3Inv_take w i hred) ?_
        intro x y hx hy
        have hx' : w.getLast? = some x := by
          have hne : w.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
          rw [← List.take_append_drop j w, List.getLast?_append_of_ne_nil _ hne]; exact hx
        have hy' : w.head? = some y := by
          have hne : w.take i ≠ [] := by intro h; rw [h] at hy; simp at hy
          rw [← List.take_append_drop i w, List.head?_append_of_ne_nil _ hne]; exact hy
        exact hcyc x y hx' hy'
      refine hg6 (w.drop j ++ w.take i) ?_ ?_ hcomp_red hcomp_prod
      · rw [List.length_append, List.length_drop, List.length_take]; omega
      · rw [List.length_append, List.length_drop, List.length_take]; omega
  have hstep : ∀ g ∈ w, g ≠ 1 := fun g hg h1 =>
    hg6 [g] (by simp) (by simp) (hmem g hg) (by simpa [wordProd] using h1)
  rw [← hlen]
  exact cayley3Inv_cycle_of_word ha hb hc w (by omega) hmem hprod hsub hstep

/-- **Dihedral Length-6 Collision Killer**: `c = b*a*b*a*b` at girth ≥ 6 forces simple `C_8` (`abcbcbac`). -/
theorem inv3_dihedral_len6_c8 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hg6 : GirthGe6 a b c) (hrel : c = b * a * b * a * b) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 8 := by
  refine inv3_c8_of_cycReduced_len8 ha hb hc hg6 [a, b, c, b, c, b, a, c] rfl ?_ ?_ ?_
  · dsimp only [Reduced3Inv]
    exact ⟨Or.inl rfl, hab, Or.inr (Or.inl rfl), hbc,
      Or.inr (Or.inr rfl), hbc.symm, Or.inr (Or.inl rfl), hbc,
      Or.inr (Or.inr rfl), hbc.symm, Or.inr (Or.inl rfl), hab.symm,
      Or.inl rfl, hac, Or.inr (Or.inr rfl)⟩
  · intro x y hx hy; simp at hx hy; subst hx; subst hy; exact hac.symm
  · simp only [wordProd, mul_one, hrel]
    have hbcb : b * (b * a * b * a * b) * b = a * b * a := by
      have : b * (b * a * b * a * b) * b = (b * b) * a * b * a * (b * b) := by group
      rw [this, hb, one_mul, mul_one]
    have hcb : (b * a * b * a * b) * b = b * a * b * a := by rw [mul_assoc, hb, mul_one]
    have s1 : a * (b * ((b * a * b * a * b) * (b * ((b * a * b * a * b) * (b * (a * (b * a * b * a * b))))))) =
        a * (b * (b * a * b * a * b) * b) * ((b * a * b * a * b) * b) * (a * (b * a * b * a * b)) := by group
    rw [s1, hbcb, hcb]
    have s2 : a * (a * b * a) * (b * a * b * a) * (a * (b * a * b * a * b)) =
        (a * a) * b * a * b * a * b * (a * a) * b * a * b * a * b := by group
    rw [s2, ha, one_mul, mul_one]
    have s3 : b * a * b * a * b * b * a * b * a * b = b * a * b * a * (b * b) * a * b * a * b := by group
    rw [s3, hb, mul_one]
    have s4 : b * a * b * a * a * b * a * b = b * a * b * (a * a) * b * a * b := by group
    rw [s4, ha, mul_one]
    have s5 : b * a * b * b * a * b = b * a * (b * b) * a * b := by group
    rw [s5, hb, mul_one]
    have s6 : b * a * a * b = b * (a * a) * b := by group
    rw [s6, ha, mul_one, hb]

/-- **Central-Product Length-6 Collision Killer**: `c*(a*b)*c = a*b` and `a*(b*c)*a = b*c`
at girth ≥ 6 force simple `C_8` (`ababcbcb`). -/
theorem inv3_central_product_c8 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hg6 : GirthGe6 a b c)
    (h1 : c * (a * b) * c = a * b) (h2 : a * (b * c) * a = b * c) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 8 := by
  have habc_cab : a * b * c = c * a * b := by
    calc a * b * c = c * (c * (a * b) * c) := by
            have : c * (c * (a * b) * c) = (c * c) * a * b * c := by group
            rw [this, hc, one_mul]
      _ = c * a * b := by rw [h1]; group
  have habc_bca : a * b * c = b * c * a := by
    calc a * b * c = (a * (b * c) * a) * a := by
            have : (a * (b * c) * a) * a = a * b * c * (a * a) := by group
            rw [this, ha, mul_one]
      _ = b * c * a := by rw [h2]
  refine inv3_c8_of_cycReduced_len8 ha hb hc hg6 [a, b, a, b, c, b, c, b] rfl ?_ ?_ ?_
  · dsimp only [Reduced3Inv]
    exact ⟨Or.inl rfl, hab, Or.inr (Or.inl rfl), hab.symm,
      Or.inl rfl, hab, Or.inr (Or.inl rfl), hbc,
      Or.inr (Or.inr rfl), hbc.symm, Or.inr (Or.inl rfl), hbc,
      Or.inr (Or.inr rfl), hbc.symm, Or.inr (Or.inl rfl)⟩
  · intro x y hx hy; simp at hx hy; subst hx; subst hy; exact hab.symm
  · simp only [wordProd, mul_one, ← mul_assoc]
    calc a * b * a * b * c * b * c * b
        = a * b * (a * b * c) * b * c * b := by group
      _ = a * b * (b * c * a) * b * c * b := by rw [habc_bca]
      _ = a * (b * b) * c * (a * b * c) * b := by group
      _ = a * c * (c * a * b) * b := by rw [hb, mul_one, habc_cab]
      _ = a * (c * c) * a * (b * b) := by group
      _ = 1 := by rw [hc, mul_one, hb, mul_one, ha]

/-- Helper: given a cyclically reduced length-16 word `w` with `wordProd w = 1`, `GirthGe6 a b c`,
no `C_8`, and no reduced length-7 word `= 1`, if `w` fails to be a simple `C_16`, then some
cyclic length-6 subword `u` of `w` (or length-6 interior of a length-8 subword) satisfies `wordProd u = 1`. -/
theorem inv3_len16_collision_reduces_to_len6 {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hg6 : GirthGe6 a b c)
    (hno7 : ∀ u : List G, u.length = 7 → Reduced3Inv a b c u → wordProd u ≠ 1)
    (hno8 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 8)
    (w : List G) (hlen : w.length = 16) (hred : Reduced3Inv a b c w)
    (hcyc : ∀ x y, w.getLast? = some x → w.head? = some y → x ≠ y)
    (hprod : wordProd w = 1)
    (hno16 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 16) :
    ∃ i : Fin 16, wordProd (((w ++ w).drop i.val).take 6) = 1 := by
  by_contra hall
  have hno6 : ∀ i : ℕ, i < 16 → wordProd (((w ++ w).drop i).take 6) ≠ 1 := by
    intro i hi h1; exact hall ⟨⟨i, hi⟩, h1⟩
  have hmem := reduced3Inv_mem hred
  have hstep : ∀ g ∈ w, g ≠ 1 := fun g hg h1 =>
    hg6 [g] (by simp) (by simp) (hmem g hg) (by simpa [wordProd] using h1)
  apply hno16
  rw [← hlen]
  refine cayley3Inv_cycle_of_word ha hb hc w (by omega) hmem hprod ?_ hstep
  intro i j hij hj h1
  have hcomp_eq : ∀ u : List G, w = w.take i ++ u ++ w.drop j → wordProd u = 1 →
      wordProd (w.drop j ++ w.take i) = 1 := by
    intro u hsp hu
    have hp := congrArg wordProd hsp
    rw [hprod, wordProd_append, wordProd_append, hu, mul_one] at hp
    rw [wordProd_append]
    have := congrArg (fun z => (wordProd (w.take i))⁻¹ * z * wordProd (w.take i)) hp.symm
    simpa [mul_assoc] using this
  have hsplit : w = w.take i ++ (w.drop i).take (j - i) ++ w.drop j := by
    have h1' := List.take_add (l := w) (i := i) (j := j - i)
    rw [Nat.add_sub_of_le (le_of_lt hij)] at h1'
    rw [← h1', List.take_append_drop]
  have hcomp_red : Reduced3Inv a b c (w.drop j ++ w.take i) := by
    refine reduced3Inv_append (reduced3Inv_drop w j hred) (reduced3Inv_take w i hred) ?_
    intro x y hx hy
    have hx' : w.getLast? = some x := by
      have hne : w.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [← List.take_append_drop j w, List.getLast?_append_of_ne_nil _ hne]; exact hx
    have hy' : w.head? = some y := by
      have hne : w.take i ≠ [] := by intro h; rw [h] at hy; simp at hy
      rw [← List.take_append_drop i w, List.head?_append_of_ne_nil _ hne]; exact hy
    exact hcyc x y hx' hy'
  have hsub_red : Reduced3Inv a b c ((w.drop i).take (j - i)) :=
    reduced3Inv_take _ _ (reduced3Inv_drop w i hred)
  -- Split by length d = j - i ∈ {1..15}
  by_cases hd5 : j - i ≤ 5
  · exact hg6 _ (by rw [List.length_take, List.length_drop]; omega)
      (by rw [List.length_take, List.length_drop]; omega) hsub_red h1
  · by_cases hd11 : 11 ≤ j - i
    · exact hg6 (w.drop j ++ w.take i)
        (by rw [List.length_append, List.length_drop, List.length_take]; omega)
        (by rw [List.length_append, List.length_drop, List.length_take]; omega)
        hcomp_red (hcomp_eq _ hsplit h1)
    · by_cases hd7 : j - i = 7
      · exact hno7 _ (by rw [List.length_take, List.length_drop]; omega) hsub_red h1
      · by_cases hd9 : j - i = 9
        · exact hno7 (w.drop j ++ w.take i)
            (by rw [List.length_append, List.length_drop, List.length_take]; omega)
            hcomp_red (hcomp_eq _ hsplit h1)
        · by_cases hd6 : j - i = 6
          · apply hno6 i (by omega)
            have heq : ((w ++ w).drop i).take 6 = (w.drop i).take 6 := by
              rw [List.drop_append_of_le_length (by omega),
                  List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            rw [heq, ← hd6]; exact h1
          · by_cases hd10 : j - i = 10
            · apply hno6 j (by omega)
              have heq : ((w ++ w).drop j).take 6 = w.drop j ++ w.take i := by
                rw [List.drop_append_of_le_length (by omega), List.take_append]
                have hlen_dj : (w.drop j).length = 16 - j := by rw [List.length_drop, hlen]
                rw [List.take_of_length_le (by omega), hlen_dj]
                have : 6 - (16 - j) = i := by omega
                rw [this]
              rw [heq]; exact hcomp_eq _ hsplit h1
            · -- Only d = j - i = 8 remains!
              have hd8 : j - i = 8 := by omega
              let u := (w.drop i).take 8
              have hu_len : u.length = 8 := by simp [u, List.length_take, List.length_drop, hlen]; omega
              have hu_red : Reduced3Inv a b c u := by simpa [u, hd8] using hsub_red
              have hu_prod : wordProd u = 1 := by simpa [u, hd8] using h1
              -- Check if u is cyclically reduced!
              have hne_u : u ≠ [] := by intro h; rw [h] at hu_len; simp at hu_len
              obtain ⟨x, hx⟩ : ∃ x, u.getLast? = some x := Option.ne_none_iff_exists'.mp (by simp [hne_u])
              obtain ⟨y, hy⟩ : ∃ y, u.head? = some y := Option.ne_none_iff_exists'.mp (by simp [hne_u])
              by_cases hxy : x ≠ y
              · exact hno8 (inv3_c8_of_cycReduced_len8 ha hb hc hg6 u hu_len hu_red
                  (fun x' y' hx' hy' => by
                    rw [hx] at hx'; rw [hy] at hy'; injection hx' with hx'; injection hy' with hy'
                    subst hx'; subst hy'; exact hxy) hu_prod)
              · -- x = y! Cancel endpoints of u to get a length-6 subword starting at i + 1!
                have heqxy : x = y := Classical.not_not.mp hxy
                subst heqxy
                have hxmem : x = a ∨ x = b ∨ x = c := by
                  have : x ∈ u := List.mem_of_head? hy
                  exact reduced3Inv_mem hu_red x this
                have hxsq : x * x = 1 := by rcases hxmem with rfl | rfl | rfl <;> assumption
                -- u = [x] ++ mid ++ [x], where mid = ((w ++ w).drop (i + 1)).take 6!
                have hmid_eq : u = [x] ++ ((w ++ w).drop (i + 1)).take 6 ++ [x] := by
                  have hmid1 : ((w ++ w).drop (i + 1)).take 6 = (u.drop 1).take 6 := by
                    have hdrop_u : u.drop 1 = ((w.drop i).drop 1).take 7 := by
                      simp [u, List.drop_take]
                    rw [hdrop_u, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
                    rw [List.drop_append_of_le_length (by omega),
                        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
                  rw [hmid1]
                  have hu1 : u = u.take 1 ++ u.drop 1 := (List.take_append_drop 1 u).symm
                  have htake1 : u.take 1 = [x] := by
                    cases hu_c : u with
                    | nil => exact absurd hu_c hne_u
                    | cons hd tl =>
                        rw [hu_c] at hy; simp at hy; subst hy; rfl
                  have hdrop1_len : (u.drop 1).length = 7 := by rw [List.length_drop, hu_len]
                  have hu2 : u.drop 1 = (u.drop 1).take 6 ++ (u.drop 1).drop 6 :=
                    (List.take_append_drop 6 (u.drop 1)).symm
                  have hlast1 : (u.drop 1).drop 6 = [x] := by
                    have hlen1 : ((u.drop 1).drop 6).length = 1 := by
                      rw [List.length_drop, hdrop1_len]
                    cases hl : (u.drop 1).drop 6 with
                    | nil => rw [hl] at hlen1; simp at hlen1
                    | cons z zs =>
                        cases zs with
                        | cons _ _ => rw [hl] at hlen1; simp at hlen1
                        | nil =>
                            have hgl : u.getLast? = some z := by
                              rw [hu1, hu2, hl]; simp
                            rw [hx] at hgl; injection hgl with hzx; subst hzx; rfl
                  calc u = u.take 1 ++ u.drop 1 := hu1
                    _ = [x] ++ u.drop 1 := by rw [htake1]
                    _ = [x] ++ ((u.drop 1).take 6 ++ (u.drop 1).drop 6) := congrArg ([x] ++ ·) hu2
                    _ = [x] ++ ((u.drop 1).take 6 ++ [x]) := by rw [hlast1]
                    _ = [x] ++ (u.drop 1).take 6 ++ [x] := by rw [List.append_assoc]
                have hmid_prod : wordProd (((w ++ w).drop (i + 1)).take 6) = 1 := by
                  have hp := congrArg wordProd hmid_eq
                  rw [hu_prod, wordProd_append, wordProd_append] at hp
                  simp only [wordProd, mul_one] at hp
                  calc wordProd (((w ++ w).drop (i + 1)).take 6)
                      = (x * x) * wordProd (((w ++ w).drop (i + 1)).take 6) * (x * x) := by
                          rw [hxsq, one_mul, mul_one]
                    _ = x * (x * wordProd (((w ++ w).drop (i + 1)).take 6) * x) * x := by group
                    _ = 1 := by rw [← hp, mul_one, hxsq]
                exact hno6 (i + 1) (by omega) hmid_prod

/-! ### Generalized Dihedral Closure (`(a * b * c)^2 = 1`) -/

/-- **Generalized Dihedral 3-Involution Theorem**:
In ANY group `G` with 3 distinct involutions `a, b, c ≠ 1` satisfying `(a * b * c)^2 = 1`,
`cayley3Inv a b c` unconditionally contains a simple `C_4`, `C_8`, or `C_16`. -/
theorem inv3_genDih_unconditional_hasPower {G : Type*} [Group G] {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgd : (a * b * c) * (a * b * c) = 1) :
    HasPow2Cycle (cayley3Inv a b c ha hb hc) := by
  by_cases h4 : HasCycleLen (cayley3Inv a b c ha hb hc) 4
  · exact hasPow2Cycle_of_c4 h4
  by_cases h8 : HasCycleLen (cayley3Inv a b c ha hb hc) 8
  · exact hasPow2Cycle_of_c8 h8
  apply hasPow2Cycle_of_c16
  have hg6 : GirthGe6 a b c := inv3_girthGe6_of_no_c4_c8 ha hb hc ha1 hb1 hc1 hab hac hbc h4 h8
  -- Key algebraic setup: x = a*b and y = a*c commute, and a inverts both!
  set x : G := a * b
  set y : G := a * c
  have hxy : x * y = y * x := by
    have h1 : a * b * c = c * b * a := by
      have hinv : (a * b * c) * (c * b * a) = 1 := by
        have s1 : a * b * c * (c * b * a) = a * b * (c * c) * b * a := by group
        rw [s1, hc, mul_one]
        have s2 : a * b * b * a = a * (b * b) * a := by group
        rw [s2, hb, mul_one, ha]
      calc a * b * c = (a * b * c) * ((a * b * c) * (c * b * a)) := by rw [hinv, mul_one]
        _ = ((a * b * c) * (a * b * c)) * (c * b * a) := by group
        _ = c * b * a := by rw [hgd, one_mul]
    have h2 : c * a * b = b * a * c := by
      calc c * a * b = c * (a * b * c) * c := by
              have : c * (a * b * c) * c = c * a * b * (c * c) := by group
              rw [this, hc, mul_one]
        _ = c * (c * b * a) * c := by rw [h1]
        _ = (c * c) * b * a * c := by group
        _ = b * a * c := by rw [hc, one_mul]
    calc x * y = a * (b * a * c) := by simp only [x, y]; group
      _ = a * (c * a * b) := by rw [← h2]
      _ = y * x := by simp only [x, y]; group
  -- Basic conjugation & inverse identities for x, y
  have hax : a * x * a = x⁻¹ := by
    have hxinv : x⁻¹ = b * a := by
      apply inv_eq_of_mul_eq_one_right
      calc x * (b * a) = a * (b * b) * a := by simp only [x]; group
        _ = 1 := by rw [hb, mul_one, ha]
    rw [hxinv]; simp only [x]
    have : a * (a * b) * a = (a * a) * b * a := by group
    rw [this, ha, one_mul]
  have hay : a * y * a = y⁻¹ := by
    have hyinv : y⁻¹ = c * a := by
      apply inv_eq_of_mul_eq_one_right
      calc y * (c * a) = a * (c * c) * a := by simp only [y]; group
        _ = 1 := by rw [hc, mul_one, ha]
    rw [hyinv]; simp only [y]
    have : a * (a * c) * a = (a * a) * c * a := by group
    rw [this, ha, one_mul]
  have hb_eq : b = a * x := by
    simp only [x]; have : a * (a * b) = (a * a) * b := by group
    rw [this, ha, one_mul]
  have hc_eq : c = a * y := by
    simp only [y]; have : a * (a * c) = (a * a) * c := by group
    rw [this, ha, one_mul]
  -- Helper: powers of x and y commute, and a inverts x^i * y^j
  have hcomm_xy : Commute x y := hxy
  have hpow_comm : ∀ i j : ℤ, x ^ i * y ^ j = y ^ j * x ^ i :=
    fun i j => (hcomm_xy.zpow_zpow i j).eq
  have hconj_pow : ∀ i j : ℤ, a * (x ^ i * y ^ j) * a = x ^ (-i) * y ^ (-j) := by
    intro i j
    have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
    have h1 : a * x ^ i * a = x ^ (-i) := by
      have : a * x ^ i * a⁻¹ = (a * x * a⁻¹) ^ i := conj_zpow.symm
      rw [ha_inv] at this; rw [this, hax, inv_zpow, zpow_neg]
    have h2 : a * y ^ j * a = y ^ (-j) := by
      have : a * y ^ j * a⁻¹ = (a * y * a⁻¹) ^ j := conj_zpow.symm
      rw [ha_inv] at this; rw [this, hay, inv_zpow, zpow_neg]
    calc a * (x ^ i * y ^ j) * a = (a * x ^ i * a) * (a * y ^ j * a) := by
            have : (a * x ^ i * a) * (a * y ^ j * a) = a * x ^ i * (a * a) * y ^ j * a := by group
            rw [this, ha, mul_one]; group
      _ = x ^ (-i) * y ^ (-j) := by rw [h1, h2]
  -- Every word of odd length in {a, b, c} has the form (x^i * y^j) * a; hence ≠ 1 (otherwise a commutes with x => C4!)
  have hno_odd : ∀ u : List G, (∀ g ∈ u, g = a ∨ g = b ∨ g = c) →
      ∃ i j : ℤ, wordProd u = if u.length % 2 = 0 then x ^ i * y ^ j else x ^ i * y ^ j * a := by
    intro u hu
    induction u with
    | nil => exact ⟨0, 0, by simp [wordProd]⟩
    | cons g gs ih =>
        obtain ⟨i, j, hgs⟩ := ih (fun z hz => hu z (List.mem_cons_of_mem g hz))
        have hg := hu g (List.mem_cons_self ..)
        have hstep_a : ∀ (i0 j0 : ℤ), a * (x ^ i0 * y ^ j0) = x ^ (-i0) * y ^ (-j0) * a := by
          intro i0 j0
          calc a * (x ^ i0 * y ^ j0) = (a * (x ^ i0 * y ^ j0) * a) * a := by
                  have : (a * (x ^ i0 * y ^ j0) * a) * a = a * (x ^ i0 * y ^ j0) * (a * a) := by group
                  rw [this, ha, mul_one]
            _ = x ^ (-i0) * y ^ (-j0) * a := by rw [hconj_pow]
        have hstep_a_odd : ∀ (i0 j0 : ℤ), a * (x ^ i0 * y ^ j0 * a) = x ^ (-i0) * y ^ (-j0) := by
          intro i0 j0
          simpa [mul_assoc] using hconj_pow i0 j0
        by_cases hev : gs.length % 2 = 0
        · have hodd : (g :: gs).length % 2 = 1 := by simp; omega
          simp only [hev, ↓reduceIte] at hgs
          simp only [wordProd, hgs, hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          rcases hg with rfl | rfl | rfl
          · exact ⟨-i, -j, hstep_a i j⟩
          · refine ⟨-(1 + i), -j, ?_⟩
            have h1 : a * x * (x ^ i * y ^ j) = a * (x ^ (1 + i) * y ^ j) := by
              rw [zpow_add, zpow_one]; group
            rw [hb_eq, h1, hstep_a]
          · refine ⟨-i, -(1 + j), ?_⟩
            have h1 : a * y * (x ^ i * y ^ j) = a * (x ^ i * y ^ (1 + j)) := by
              calc a * y * (x ^ i * y ^ j) = a * ((y * x ^ i) * y ^ j) := by group
                _ = a * ((x ^ i * y) * y ^ j) := by rw [← zpow_one y, ← hpow_comm, zpow_one]
                _ = a * (x ^ i * (y * y ^ j)) := by group
                _ = a * (x ^ i * y ^ (1 + j)) := by rw [zpow_add, zpow_one]
            rw [hc_eq, h1, hstep_a]
        · have hodd : gs.length % 2 = 1 := by omega
          have hev2 : (g :: gs).length % 2 = 0 := by simp; omega
          simp only [hev, ↓reduceIte] at hgs
          simp only [wordProd, hgs, hev2, ↓reduceIte]
          rcases hg with rfl | rfl | rfl
          · exact ⟨-i, -j, hstep_a_odd i j⟩
          · refine ⟨-(1 + i), -j, ?_⟩
            have h1 : a * x * (x ^ i * y ^ j * a) = a * (x ^ (1 + i) * y ^ j * a) := by
              rw [zpow_add, zpow_one]; group
            rw [hb_eq, h1, hstep_a_odd]
          · refine ⟨-i, -(1 + j), ?_⟩
            have h1 : a * y * (x ^ i * y ^ j * a) = a * (x ^ i * y ^ (1 + j) * a) := by
              calc a * y * (x ^ i * y ^ j * a) = a * ((y * x ^ i) * y ^ j * a) := by group
                _ = a * ((x ^ i * y) * y ^ j * a) := by rw [← zpow_one y, ← hpow_comm, zpow_one]
                _ = a * (x ^ i * (y * y ^ j) * a) := by group
                _ = a * (x ^ i * y ^ (1 + j) * a) := by rw [zpow_add, zpow_one]
            rw [hc_eq, h1, hstep_a_odd]
  have hno7 : ∀ u : List G, u.length = 7 → Reduced3Inv a b c u → wordProd u ≠ 1 := by
    intro u hlen7 hred7 hprod7
    obtain ⟨i, j, hu⟩ := hno_odd u (reduced3Inv_mem hred7)
    rw [hlen7] at hu
    simp only [show (7 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte] at hu
    rw [hprod7] at hu
    -- 1 = x^i * y^j * a => a = x^i * y^j => a commutes with x => (a*b)^2 = 1 => C4!
    have ha_eq : a = x ^ i * y ^ j := by
      calc a = 1 * a := (one_mul a).symm
        _ = (x ^ i * y ^ j * a) * a := by rw [hu]
        _ = x ^ i * y ^ j := by rw [mul_assoc, ha, mul_one]
    have hax_comm : a * x = x * a := by
      rw [ha_eq]
      calc (x ^ i * y ^ j) * x = x ^ i * (y ^ j * x) := mul_assoc _ _ _
        _ = x ^ i * (x * y ^ j) := by rw [← zpow_one x, ← hpow_comm, zpow_one]
        _ = (x ^ i * x) * y ^ j := by group
        _ = (x * x ^ i) * y ^ j := by rw [← zpow_add_one, ← zpow_one_add, add_comm]
        _ = x * (x ^ i * y ^ j) := mul_assoc _ _ _
    have hcomm_ab : a * b * a * b = 1 := by
      have : x * x = 1 := by
        calc x * x = (x * (a * a)) * x := by rw [ha, mul_one]
          _ = ((x * a) * a) * x := by group
          _ = (a * x * a) * x := by rw [← hax_comm]
          _ = x⁻¹ * x := by rw [hax]
          _ = 1 := inv_mul_cancel x
      simpa [x, mul_assoc] using this
    exact h4 (inv3_c4_of_comm ha hb hc ha1 hb1 hab hcomm_ab)
  -- Helper: evaluate any 2-step pair in {a, b, c} in terms of x, y
  have hmul_xy : ∀ (i1 j1 i2 j2 : ℤ),
      (x ^ i1 * y ^ j1) * (x ^ i2 * y ^ j2) = x ^ (i1 + i2) * y ^ (j1 + j2) := by
    intro i1 j1 i2 j2
    calc (x ^ i1 * y ^ j1) * (x ^ i2 * y ^ j2)
        = x ^ i1 * (y ^ j1 * x ^ i2) * y ^ j2 := by group
      _ = x ^ i1 * (x ^ i2 * y ^ j1) * y ^ j2 := by rw [← hpow_comm]
      _ = (x ^ i1 * x ^ i2) * (y ^ j1 * y ^ j2) := by group
      _ = x ^ (i1 + i2) * y ^ (j1 + j2) := by rw [← zpow_add, ← zpow_add]
  have hab_p : a * b = x ^ (1 : ℤ) * y ^ (0 : ℤ) := by simp [x]
  have hba_p : b * a = x ^ (-1 : ℤ) * y ^ (0 : ℤ) := by
    rw [hb_eq, zpow_zero, mul_one, zpow_neg_one]; exact hax
  have hac_p : a * c = x ^ (0 : ℤ) * y ^ (1 : ℤ) := by simp [y]
  have hca_p : c * a = x ^ (0 : ℤ) * y ^ (-1 : ℤ) := by
    rw [hc_eq, zpow_zero, one_mul, zpow_neg_one]; exact hay
  have hbc_p : b * c = x ^ (-1 : ℤ) * y ^ (1 : ℤ) := by
    calc b * c = (b * a) * (a * c) := by
            have : b * a * (a * c) = b * (a * a) * c := by group
            rw [this, ha, mul_one]
      _ = (x ^ (-1 : ℤ) * y ^ (0 : ℤ)) * (x ^ (0 : ℤ) * y ^ (1 : ℤ)) := by rw [hba_p, hac_p]
      _ = x ^ (-1 : ℤ) * y ^ (1 : ℤ) := by rw [hmul_xy]; norm_num
  have hcb_p : c * b = x ^ (1 : ℤ) * y ^ (-1 : ℤ) := by
    calc c * b = (c * a) * (a * b) := by
            have : c * a * (a * b) = c * (a * a) * b := by group
            rw [this, ha, mul_one]
      _ = (x ^ (0 : ℤ) * y ^ (-1 : ℤ)) * (x ^ (1 : ℤ) * y ^ (0 : ℤ)) := by rw [hca_p, hab_p]
      _ = x ^ (1 : ℤ) * y ^ (-1 : ℤ) := by rw [hmul_xy]; norm_num
  -- Helper: any vector (i, j) = 1 implies (-i, -j) = 1
  have hneg_v : ∀ i j : ℤ, x ^ i * y ^ j = 1 → x ^ (-i) * y ^ (-j) = 1 := by
    intro i j h
    calc x ^ (-i) * y ^ (-j) = a * (x ^ i * y ^ j) * a := (hconj_pow i j).symm
      _ = 1 := by rw [h, mul_one, ha]
  -- Eliminate ALL 11 forbidden vectors (6 from C4, 5 from C8):
  have hforb : ∀ (w : List G), w.length = 4 ∨ w.length = 8 →
      Reduced3Inv a b c w →
      (∀ u v, w.getLast? = some u → w.head? = some v → u ≠ v) →
      wordProd w ≠ 1 := by
    intro w hlenw hredw hcycw hprodw
    rcases hlenw with h4w | h8w
    · exact hg6 w (by omega) (by omega) hredw hprodw
    · exact h8 (inv3_c8_of_cycReduced_len8 ha hb hc hg6 w h8w hredw hcycw hprodw)
  have hba : b ≠ a := hab.symm; have hca : c ≠ a := hac.symm; have hcb : c ≠ b := hbc.symm
  have hv_20 : x ^ (2 : ℤ) * y ^ (0 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, a, b] (Or.inl rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hab.symm
    · have : wordProd [a, b, a, b] = (a * b) * (a * b) := by simp [wordProd]; group
      rw [this, hab_p, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_02 : x ^ (0 : ℤ) * y ^ (2 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, c, a, c] (Or.inl rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hac.symm
    · have : wordProd [a, c, a, c] = (a * c) * (a * c) := by simp [wordProd]; group
      rw [this, hac_p, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_2m2 : x ^ (2 : ℤ) * y ^ (-2 : ℤ) ≠ 1 := fun hv => by
    apply hforb [c, b, c, b] (Or.inl rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hbc
    · have : wordProd [c, b, c, b] = (c * b) * (c * b) := by simp [wordProd]; group
      rw [this, hcb_p, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_2m1 : x ^ (2 : ℤ) * y ^ (-1 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, c, b] (Or.inl rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hab.symm
    · have : wordProd [a, b, c, b] = (a * b) * (c * b) := by simp [wordProd]; group
      rw [this, hab_p, hcb_p, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_11 : x ^ (1 : ℤ) * y ^ (1 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, a, c] (Or.inl rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hac.symm
    · have : wordProd [a, b, a, c] = (a * b) * (a * c) := by simp [wordProd]; group
      rw [this, hab_p, hac_p, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_1m2 : x ^ (1 : ℤ) * y ^ (-2 : ℤ) ≠ 1 := fun hv => by
    apply hforb [c, a, c, b] (Or.inl rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hbc
    · have : wordProd [c, a, c, b] = (c * a) * (c * b) := by simp [wordProd]; group
      rw [this, hca_p, hcb_p, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_12 : x ^ (1 : ℤ) * y ^ (2 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, a, b, a, c, b, c] (Or.inr rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hac.symm
    · have : wordProd [a, b, a, b, a, c, b, c] = (a * b) * (a * b) * (a * c) * (b * c) := by simp [wordProd]; group
      rw [this, hab_p, hac_p, hbc_p, hmul_xy, hmul_xy, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_21 : x ^ (2 : ℤ) * y ^ (1 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, c, b, a, c, a, c] (Or.inr rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hac.symm
    · have : wordProd [a, b, c, b, a, c, a, c] = (a * b) * (c * b) * (a * c) * (a * c) := by simp [wordProd]; group
      rw [this, hab_p, hcb_p, hac_p, hmul_xy, hmul_xy, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_3m2 : x ^ (3 : ℤ) * y ^ (-2 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, a, b, c, a, c, b] (Or.inr rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hab.symm
    · have : wordProd [a, b, a, b, c, a, c, b] = (a * b) * (a * b) * (c * a) * (c * b) := by simp [wordProd]; group
      rw [this, hab_p, hca_p, hcb_p, hmul_xy, hmul_xy, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_3m1 : x ^ (3 : ℤ) * y ^ (-1 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, c, b, c, b, a, c] (Or.inr rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hac.symm
    · have : wordProd [a, b, c, b, c, b, a, c] = (a * b) * (c * b) * (c * b) * (a * c) := by simp [wordProd]; group
      rw [this, hab_p, hcb_p, hac_p, hmul_xy, hmul_xy, hmul_xy]; norm_num at hv ⊢; exact hv
  have hv_30 : x ^ (3 : ℤ) * y ^ (0 : ℤ) ≠ 1 := fun hv => by
    apply hforb [a, b, a, b, c, b, a, c] (Or.inr rfl)
    · dsimp only [Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
    · intro u v hu hv'; simp at hu hv'; subst hu; subst hv'; exact hac.symm
    · have : wordProd [a, b, a, b, c, b, a, c] = (a * b) * (a * b) * (c * b) * (a * c) := by simp [wordProd]; group
      rw [this, hab_p, hcb_p, hac_p, hmul_xy, hmul_xy, hmul_xy]; norm_num at hv ⊢; exact hv
  -- Now apply `inv3_len16_collision_reduces_to_len6` to W_GD = abababcacababcbc!
  let wgd : List G := [a, b, a, b, a, b, c, a, c, a, b, a, b, c, b, c]
  have hwgd_red : Reduced3Inv a b c wgd := by
    dsimp only [wgd, Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
  have hwgd_cyc : ∀ u v, wgd.getLast? = some u → wgd.head? = some v → u ≠ v := by
    intro u v hu hv'; simp [wgd] at hu hv'; subst hu; subst hv'; exact hac.symm
  have hwgd_prod : wordProd wgd = 1 := by
    have : wordProd wgd = (a * b) * (a * b) * (a * b) * (c * a) * (c * a) * (b * a) * (b * c) * (b * c) := by
      simp [wgd, wordProd]; group
    rw [this, hab_p, hca_p, hba_p, hbc_p,
        hmul_xy, hmul_xy, hmul_xy, hmul_xy, hmul_xy, hmul_xy, hmul_xy]
    norm_num
  by_contra hno16
  obtain ⟨i, hi⟩ := inv3_len16_collision_reduces_to_len6 ha hb hc hg6 hno7 h8 wgd rfl
    hwgd_red hwgd_cyc hwgd_prod hno16
  fin_cases i <;>
    simp only [wgd, List.cons_append, List.nil_append, List.drop, List.take,
      wordProd, mul_one] at hi
  -- Each of the 16 cases evaluates to ± one of our 11 forbidden vectors!
  · -- i=0: ababab -> (3, 0)
    have : a * (b * (a * (b * (a * b)))) = (a * b) * (a * b) * (a * b) := by group
    rw [this, hab_p, hmul_xy, hmul_xy] at hi; exact hv_30 (by simpa using hi)
  · -- i=1: bababc -> (-3, 1)
    have : b * (a * (b * (a * (b * c)))) = (b * a) * (b * a) * (b * c) := by group
    rw [this, hba_p, hbc_p, hmul_xy, hmul_xy] at hi
    exact hv_3m1 (by simpa using hneg_v (-3) 1 (by simpa using hi))
  · -- i=2: ababca -> (2, -1)
    have : a * (b * (a * (b * (c * a)))) = (a * b) * (a * b) * (c * a) := by group
    rw [this, hab_p, hca_p, hmul_xy, hmul_xy] at hi; exact hv_2m1 (by simpa using hi)
  · -- i=3: babcac -> (-2, 2)
    have : b * (a * (b * (c * (a * c)))) = (b * a) * (b * c) * (a * c) := by group
    rw [this, hba_p, hbc_p, hac_p, hmul_xy, hmul_xy] at hi
    exact hv_2m2 (by simpa using hneg_v (-2) 2 (by simpa using hi))
  · -- i=4: abcaca -> (1, -2)
    have : a * (b * (c * (a * (c * a)))) = (a * b) * (c * a) * (c * a) := by group
    rw [this, hab_p, hca_p, hmul_xy, hmul_xy] at hi; exact hv_1m2 (by simpa using hi)
  · -- i=5: bcacab -> (0, 2)
    have : b * (c * (a * (c * (a * b)))) = (b * c) * (a * c) * (a * b) := by group
    rw [this, hbc_p, hac_p, hab_p, hmul_xy, hmul_xy] at hi; exact hv_02 (by simpa using hi)
  · -- i=6: cacaba -> (-1, -2)
    have : c * (a * (c * (a * (b * a)))) = (c * a) * (c * a) * (b * a) := by group
    rw [this, hca_p, hba_p, hmul_xy, hmul_xy] at hi
    exact hv_12 (by simpa using hneg_v (-1) (-2) (by simpa using hi))
  · -- i=7: acabab -> (2, 1)
    have : a * (c * (a * (b * (a * b)))) = (a * c) * (a * b) * (a * b) := by group
    rw [this, hac_p, hab_p, hmul_xy, hmul_xy] at hi; exact hv_21 (by simpa using hi)
  · -- i=8: cababc -> (-2, 0)
    have : c * (a * (b * (a * (b * c)))) = (c * a) * (b * a) * (b * c) := by group
    rw [this, hca_p, hba_p, hbc_p, hmul_xy, hmul_xy] at hi
    exact hv_20 (by simpa using hneg_v (-2) 0 (by simpa using hi))
  · -- i=9: ababcb -> (3, -1)
    have : a * (b * (a * (b * (c * b)))) = (a * b) * (a * b) * (c * b) := by group
    rw [this, hab_p, hcb_p, hmul_xy, hmul_xy] at hi; exact hv_3m1 (by simpa using hi)
  · -- i=10: babcbc -> (-3, 2)
    have : b * (a * (b * (c * (b * c)))) = (b * a) * (b * c) * (b * c) := by group
    rw [this, hba_p, hbc_p, hmul_xy, hmul_xy] at hi
    exact hv_3m2 (by simpa using hneg_v (-3) 2 (by simpa using hi))
  · -- i=11: abcbca -> (2, -2)
    have : a * (b * (c * (b * (c * a)))) = (a * b) * (c * b) * (c * a) := by group
    rw [this, hab_p, hcb_p, hca_p, hmul_xy, hmul_xy] at hi; exact hv_2m2 (by simpa using hi)
  · -- i=12: bcbcab -> (-1, 2)
    have : b * (c * (b * (c * (a * b)))) = (b * c) * (b * c) * (a * b) := by group
    rw [this, hbc_p, hab_p, hmul_xy, hmul_xy] at hi
    exact hv_1m2 (by simpa using hneg_v (-1) 2 (by simpa using hi))
  · -- i=13: cbcaba -> (0, -2)
    have : c * (b * (c * (a * (b * a)))) = (c * b) * (c * a) * (b * a) := by group
    rw [this, hcb_p, hca_p, hba_p, hmul_xy, hmul_xy] at hi
    exact hv_02 (by simpa using hneg_v 0 (-2) (by simpa using hi))
  · -- i=14: bcabab -> (1, 1)
    have : b * (c * (a * (b * (a * b)))) = (b * c) * (a * b) * (a * b) := by group
    rw [this, hbc_p, hab_p, hmul_xy, hmul_xy] at hi; exact hv_11 (by simpa using hi)
  · -- i=15: cababa -> (-2, -1)
    have : c * (a * (b * (a * (b * a)))) = (c * a) * (b * a) * (b * a) := by group
    rw [this, hca_p, hba_p, hmul_xy, hmul_xy] at hi
    exact hv_21 (by simpa using hneg_v (-2) (-1) (by simpa using hi))

/-! ### Metabelian Master Theorem 1 (Zero-Girth, All Orders, Finite or Infinite!) -/

/-- A group `G` is metabelian if its commutator subgroup `commutator G` is abelian. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ x y : G, x ∈ commutator G → y ∈ commutator G → x * y = y * x

/-- In ANY metabelian group, if an involution `x ∈ {a, b, c}` lies in `commutator G`,
then `x` commutes with `y * x * y ∈ commutator G`, forcing `(x * y)^4 = 1` and hence `C_4 ∨ C_8`! -/
theorem metabelian_gen_not_in_commutator {G : Type*} [Group G]
    (hmet : IsMetabelian G) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (ha_comm : a ∈ commutator G) :
    HasCycleLen (cayley3Inv a b c ha hb hc) 4 ∨
    HasCycleLen (cayley3Inv a b c ha hb hc) 8 := by
  have hbab_comm : b * a * b ∈ commutator G := by
    have hnorm : (commutator G).Normal := inferInstance
    have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
    have := hnorm.conj_mem a ha_comm b
    simpa [hb_inv, mul_assoc] using this
  have hcomm : a * (b * a * b) = (b * a * b) * a := hmet a (b * a * b) ha_comm hbab_comm
  have hord4 : (a * b) ^ 4 = 1 := by
    have h1 : (a * b * a * b) = (b * a * b * a) := by simpa [mul_assoc] using hcomm
    have hinv : (a * b * a * b) * (b * a * b * a) = 1 := by
      have s1 : a * b * a * b * (b * a * b * a) = a * b * a * (b * b) * a * b * a := by group
      rw [s1, hb, mul_one]
      have s2 : a * b * a * a * b * a = a * b * (a * a) * b * a := by group
      rw [s2, ha, mul_one]
      have s3 : a * b * b * a = a * (b * b) * a := by group
      rw [s3, hb, mul_one, ha]
    have : (a * b) ^ 4 = (a * b * a * b) * (a * b * a * b) := by
      simp only [pow_succ, pow_zero, one_mul]; group
    calc (a * b) ^ 4 = (a * b * a * b) * (a * b * a * b) := this
      _ = (a * b * a * b) * (b * a * b * a) := by rw [h1]
      _ = 1 := hinv
  exact inv3_c4_or_c8_of_ord4 ha hb hc ha1 hb1 hab hord4

/-- Exact metabelian commutator identity: `W_{a,b;c} = ababcabcbabacbac = 1` in EVERY metabelian group! -/
theorem metabelian_w16_eq_one {G : Type*} [Group G]
    (hmet : IsMetabelian G) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    wordProd [a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c] = 1 := by
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hu_mem : a * b * a * b ∈ commutator G := by
    have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    have : ⁅a, b⁆ = a * b * a * b := by simp [commutatorElement_def, ha_inv, hb_inv, mul_assoc]
    rwa [← this]
  have hv_mem : c * a * b * c * b * a ∈ commutator G := by
    have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top (a * b))
    have : ⁅c, a * b⁆ = c * a * b * c * b * a := by
      simp [commutatorElement_def, ha_inv, hb_inv, hc_inv, mul_assoc]
    rwa [← this]
  have hcomm := hmet _ _ hu_mem hv_mem
  have h1 : (a * b * a * b) * (c * a * b * c * b * a) * (b * a * b * a) * (a * b * c * b * a * c) = 1 := by
    rw [hcomm]
    have s1 : (c * a * b * c * b * a) * (a * b * a * b) * (b * a * b * a) * (a * b * c * b * a * c) =
        (c * a * b * c * b * a) * ((a * b * a * b) * (b * a * b * a)) * (a * b * c * b * a * c) := by group
    rw [s1]
    have hinv1 : (a * b * a * b) * (b * a * b * a) = 1 := by
      have t1 : a * b * a * b * (b * a * b * a) = a * b * a * (b * b) * a * b * a := by group
      rw [t1, hb, mul_one]
      have t2 : a * b * a * a * b * a = a * b * (a * a) * b * a := by group
      rw [t2, ha, mul_one]
      have t3 : a * b * b * a = a * (b * b) * a := by group
      rw [t3, hb, mul_one, ha]
    rw [hinv1, mul_one]
    have t1 : (c * a * b * c * b * a) * (a * b * c * b * a * c) =
        c * a * b * c * b * (a * a) * b * c * b * a * c := by group
    rw [t1, ha, mul_one]
    have t2 : c * a * b * c * b * b * c * b * a * c = c * a * b * c * (b * b) * c * b * a * c := by group
    rw [t2, hb, mul_one]
    have t3 : c * a * b * c * c * b * a * c = c * a * b * (c * c) * b * a * c := by group
    rw [t3, hc, mul_one]
    have t4 : c * a * b * b * a * c = c * a * (b * b) * a * c := by group
    rw [t4, hb, mul_one]
    have t5 : c * a * a * c = c * (a * a) * c := by group
    rw [t5, ha, mul_one, hc]
  -- Now simplify (b*a)*(b*a*b*a)*(a*b) = b*a*b*a in h1!
  have hmid : (b * a) * (b * a * b * a) * (a * b) = b * a * b * a := by
    have t1 : (b * a) * (b * a * b * a) * (a * b) = b * a * b * a * b * (a * a) * b := by group
    rw [t1, ha, mul_one]
    have t2 : b * a * b * a * b * b = b * a * b * a * (b * b) := by group
    rw [t2, hb, mul_one]
  calc wordProd [a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c]
      = (a * b * a * b) * (c * a * b * c) * (b * a * b * a) * (c * b * a * c) := by
          simp [wordProd]; group
    _ = (a * b * a * b) * (c * a * b * c) * ((b * a) * (b * a * b * a) * (a * b)) * (c * b * a * c) := by
          rw [hmid]
    _ = (a * b * a * b) * (c * a * b * c * b * a) * (b * a * b * a) * (a * b * c * b * a * c) := by
          group
    _ = 1 := h1

/-- Helper: in any metabelian group with 3 involutions and no `C_4, C_8`, NO reduced length-7 word equals `1`!
Proof: every length-7 reduced word on `{a, b, c}` has counts either `(3, 2, 2)` (putting the count-3
generator in `commutator G` → `C_4 ∨ C_8`) or `(3, 3, 1)` (giving a `(3, 3, 1)` 7-cycle → `C_4`). -/
theorem metabelian_inv3_no_len7 {G : Type*} [Group G]
    (hmet : IsMetabelian G) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hno4 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 4)
    (hno8 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 8)
    (u : List G) (hlen : u.length = 7) (hred : Reduced3Inv a b c u) :
    wordProd u ≠ 1 := by
  have hg6 := inv3_girthGe6_of_no_c4_c8 ha hb hc ha1 hb1 hc1 hab hac hbc hno4 hno8
  -- No generator is in commutator G:
  have hna : a ∉ commutator G := fun h => by
    rcases metabelian_gen_not_in_commutator hmet ha hb hc ha1 hb1 hab h with h4 | h8
    · exact hno4 h4
    · exact hno8 h8
  have hnb : b ∉ commutator G := fun h => by
    rcases metabelian_gen_not_in_commutator hmet hb ha hc hb1 ha1 hab.symm h with h4 | h8
    · exact hno4 (cayley3Inv_swap_ab ha hb hc h4)
    · exact hno8 (cayley3Inv_swap_ab ha hb hc h8)
  have hnc : c ∉ commutator G := fun h => by
    rcases metabelian_gen_not_in_commutator hmet hc ha hb hc1 ha1 hac.symm h with h4 | h8
    · exact hno4 (cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha h4))
    · exact hno8 (cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha h8))
  -- Abelianization map q : G →* G ⧸ commutator G
  let q := QuotientGroup.mk' (commutator G)
  have hq_comm : ∀ x y : G, q x * q y = q y * q x := by
    intro x y
    rw [← map_mul, ← map_mul]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hmem : (x * y)⁻¹ * (y * x) ∈ commutator G := by
      have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹)
      have : ⁅y⁻¹, x⁻¹⁆ = (x * y)⁻¹ * (y * x) := by
        simp [commutatorElement_def, mul_assoc]
      rwa [← this]
    exact hmem
  have hqa2 : q a * q a = 1 := by rw [← map_mul, ha, map_one]
  have hqb2 : q b * q b = 1 := by rw [← map_mul, hb, map_one]
  have hqc2 : q c * q c = 1 := by rw [← map_mul, hc, map_one]
  -- q(wordProd u) = (q a)^na * (q b)^nb * (q c)^nc in G / G'
  -- Cleaner: define exact counts using DecidableEq via classical!
  classical
  let ca (l : List G) : ℕ := l.count a
  let cb (l : List G) : ℕ := l.count b
  let cc (l : List G) : ℕ := l.count c
  have hsum_cnt : ∀ l : List G, (∀ g ∈ l, g = a ∨ g = b ∨ g = c) →
      ca l + cb l + cc l = l.length := by
    intro l hl
    induction l with
    | nil => simp [ca, cb, cc]
    | cons x xs ih =>
        have hxs := ih (fun g hg => hl g (List.mem_cons_of_mem x hg))
        rcases hl x (List.mem_cons_self ..) with hx | hx | hx
        · rw [hx]; dsimp only [ca, cb, cc] at hxs ⊢
          simp only [List.count_cons, List.length_cons, beq_iff_eq]; split_ifs <;> simp_all <;> omega
        · rw [hx]; dsimp only [ca, cb, cc] at hxs ⊢
          simp only [List.count_cons, List.length_cons, beq_iff_eq]; split_ifs <;> simp_all <;> omega
        · rw [hx]; dsimp only [ca, cb, cc] at hxs ⊢
          simp only [List.count_cons, List.length_cons, beq_iff_eq]; split_ifs <;> simp_all <;> omega
  have hq_cnt : ∀ l : List G, (∀ g ∈ l, g = a ∨ g = b ∨ g = c) →
      q (wordProd l) = (q a) ^ (ca l % 2) * (q b) ^ (cb l % 2) * (q c) ^ (cc l % 2) := by
    intro l hl
    have hpow2 : ∀ (g : G) (hg : q g * q g = 1) (k : ℕ), (q g) ^ (k + 1) = (q g) ^ ((k + 1) % 2) := by
      intro g hg k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, ih]
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1
          · have : (k + 1 + 1) % 2 = 1 := by omega
            rw [h0, this]; simp
          · have : (k + 1 + 1) % 2 = 0 := by omega
            rw [h1, this]; simp [hg]
    have hpow_mod : ∀ (g : G) (hg : q g * q g = 1) (k : ℕ), (q g) ^ k = (q g) ^ (k % 2) := by
      intro g hg k
      cases k with
      | zero => simp
      | succ k => exact hpow2 g hg k
    induction l with
    | nil => simp [wordProd, ca, cb, cc]
    | cons x xs ih =>
        have hxs := ih (fun g hg => hl g (List.mem_cons_of_mem x hg))
        simp only [wordProd, map_mul, hxs]
        rcases hl x (List.mem_cons_self ..) with hx | hx | hx
        · rw [hx]
          have hca : ca (a :: xs) = ca xs + 1 := by simp [ca]
          have hcb : cb (a :: xs) = cb xs := by dsimp only [cb]; simp only [List.count_cons, beq_iff_eq]; split_ifs <;> simp_all
          have hcc : cc (a :: xs) = cc xs := by dsimp only [cc]; simp only [List.count_cons, beq_iff_eq]; split_ifs <;> simp_all
          rw [hca, hcb, hcc, ← mul_assoc, ← mul_assoc]
          congr 2
          rw [← pow_succ', hpow_mod a hqa2]; congr 1; omega
        · rw [hx]
          have hca : ca (b :: xs) = ca xs := by dsimp only [ca]; simp only [List.count_cons, beq_iff_eq]; split_ifs <;> simp_all
          have hcb : cb (b :: xs) = cb xs + 1 := by simp [cb]
          have hcc : cc (b :: xs) = cc xs := by dsimp only [cc]; simp only [List.count_cons, beq_iff_eq]; split_ifs <;> simp_all
          rw [hca, hcb, hcc]
          have hmove : q b * ((q a) ^ (ca xs % 2) * (q b) ^ (cb xs % 2) * (q c) ^ (cc xs % 2)) =
              (q a) ^ (ca xs % 2) * (q b * (q b) ^ (cb xs % 2)) * (q c) ^ (cc xs % 2) := by
            have hba_q : q b * (q a) ^ (ca xs % 2) = (q a) ^ (ca xs % 2) * q b := by
              rcases Nat.mod_two_eq_zero_or_one (ca xs) with h0 | h1; · simp [h0]
              · simp [h1, hq_comm]
            calc q b * ((q a) ^ (ca xs % 2) * (q b) ^ (cb xs % 2) * (q c) ^ (cc xs % 2))
                = (q b * (q a) ^ (ca xs % 2)) * (q b) ^ (cb xs % 2) * (q c) ^ (cc xs % 2) := by group
              _ = ((q a) ^ (ca xs % 2) * q b) * (q b) ^ (cb xs % 2) * (q c) ^ (cc xs % 2) := by rw [hba_q]
              _ = (q a) ^ (ca xs % 2) * (q b * (q b) ^ (cb xs % 2)) * (q c) ^ (cc xs % 2) := by group
          rw [hmove]
          congr 2
          rw [← pow_succ', hpow_mod b hqb2]; congr 1; omega
        · rw [hx]
          have hca : ca (c :: xs) = ca xs := by dsimp only [ca]; simp only [List.count_cons, beq_iff_eq]; split_ifs <;> simp_all
          have hcb : cb (c :: xs) = cb xs := by dsimp only [cb]; simp only [List.count_cons, beq_iff_eq]; split_ifs <;> simp_all
          have hcc : cc (c :: xs) = cc xs + 1 := by simp [cc]
          rw [hca, hcb, hcc]
          have hmove : q c * ((q a) ^ (ca xs % 2) * (q b) ^ (cb xs % 2) * (q c) ^ (cc xs % 2)) =
              (q a) ^ (ca xs % 2) * (q b) ^ (cb xs % 2) * (q c * (q c) ^ (cc xs % 2)) := by
            have hca_q : q c * (q a) ^ (ca xs % 2) = (q a) ^ (ca xs % 2) * q c := by
              rcases Nat.mod_two_eq_zero_or_one (ca xs) with h0 | h1; · simp [h0]
              · simp [h1, hq_comm]
            have hcb_q : q c * (q b) ^ (cb xs % 2) = (q b) ^ (cb xs % 2) * q c := by
              rcases Nat.mod_two_eq_zero_or_one (cb xs) with h0 | h1; · simp [h0]
              · simp [h1, hq_comm]
            calc q c * ((q a) ^ (ca xs % 2) * (q b) ^ (cb xs % 2) * (q c) ^ (cc xs % 2))
                = (q c * (q a) ^ (ca xs % 2)) * (q b) ^ (cb xs % 2) * (q c) ^ (cc xs % 2) := by group
              _ = (q a) ^ (ca xs % 2) * (q c * (q b) ^ (cb xs % 2)) * (q c) ^ (cc xs % 2) := by rw [hca_q]; group
              _ = (q a) ^ (ca xs % 2) * (q b) ^ (cb xs % 2) * (q c * (q c) ^ (cc xs % 2)) := by rw [hcb_q]; group
          rw [hmove]
          congr 1
          rw [← pow_succ', hpow_mod c hqc2]; congr 1; omega
  -- Helper: in any reduced list of length 7, no generator appears ≥ 5 times (and if cyclically reduced, ≤ 3 times!)
  intro hprod
  have hmem := reduced3Inv_mem hred
  have hsum7 : ca u + cb u + cc u = 7 := by rw [hsum_cnt u hmem, hlen]
  have hq1 : (q a) ^ (ca u % 2) * (q b) ^ (cb u % 2) * (q c) ^ (cc u % 2) = 1 := by
    rw [← hq_cnt u hmem, hprod, map_one]
  -- If two parities are 0 and one is 1, that generator is in commutator G!
  have hpar_kill : ¬ (ca u % 2 = 1 ∧ cb u % 2 = 0 ∧ cc u % 2 = 0) ∧
                   ¬ (ca u % 2 = 0 ∧ cb u % 2 = 1 ∧ cc u % 2 = 0) ∧
                   ¬ (ca u % 2 = 0 ∧ cb u % 2 = 0 ∧ cc u % 2 = 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hq1; simp only [pow_one, pow_zero, mul_one] at hq1
      exact hna ((QuotientGroup.eq_one_iff a).mp hq1)
    · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hq1; simp only [pow_one, pow_zero, one_mul, mul_one] at hq1
      exact hnb ((QuotientGroup.eq_one_iff b).mp hq1)
    · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hq1; simp only [pow_one, pow_zero, one_mul] at hq1
      exact hnc ((QuotientGroup.eq_one_iff c).mp hq1)
  -- Since ca + cb + cc = 7 is odd, the ONLY remaining parity is (1, 1, 1)!
  have hodd_all : ca u % 2 = 1 ∧ cb u % 2 = 1 ∧ cc u % 2 = 1 := by omega
  -- In a reduced list of length 7, at most 4 entries can equal any single generator,
  -- and if the first and last entries are equal, cancelling them gives a reduced length-5 word = 1 (contradicting hg6)!
  match u with
  | [w1, w2, w3, w4, w5, w6, w7] =>
      by_cases h17 : w1 = w7
      · subst h17
        have hw1m := hred.1
        have hw1sq : w1 * w1 = 1 := by rcases hw1m with rfl | rfl | rfl <;> assumption
        have hmid5 : wordProd [w2, w3, w4, w5, w6] = 1 := by
          simp only [wordProd, mul_one] at hprod ⊢
          calc w2 * (w3 * (w4 * (w5 * w6)))
              = (w1 * w1) * (w2 * (w3 * (w4 * (w5 * w6)))) * (w1 * w1) := by rw [hw1sq, one_mul, mul_one]
            _ = w1 * (w1 * (w2 * (w3 * (w4 * (w5 * (w6 * w1)))))) * w1 := by group
            _ = 1 := by rw [hprod, mul_one, hw1sq]
        have hred5 : Reduced3Inv a b c [w2, w3, w4, w5, w6] := by
          exact reduced3Inv_take _ 5 (reduced3Inv_drop [w1, w2, w3, w4, w5, w6, w1] 1 hred)
        exact hg6 [w2, w3, w4, w5, w6] (by simp) (by simp) hred5 hmid5
      · -- Cyclically reduced of length 7 with ALL THREE counts odd (≥ 1) and sum 7!
        -- Any letter appearing 4 times would be even; any letter appearing ≥ 5 times has adjacent repeat!
        -- So the counts MUST be a permutation of (3, 3, 1)!
        -- Let's verify max count ≤ 3 for a cyclically reduced length-7 list:
        have hmax3 : ∀ g : G, [w1, w2, w3, w4, w5, w6, w7].count g ≤ 3 := by
          intro g
          have h12 := hred.2.1; have h23 := hred.2.2.2.1; have h34 := hred.2.2.2.2.2.1
          have h45 := hred.2.2.2.2.2.2.2.1; have h56 := hred.2.2.2.2.2.2.2.2.2.1
          have h67 := hred.2.2.2.2.2.2.2.2.2.2.2.1
          let ind : G → ℕ := fun x => if x = g then 1 else 0
          have hcnt : [w1, w2, w3, w4, w5, w6, w7].count g =
              ind w1 + ind w2 + ind w3 + ind w4 + ind w5 + ind w6 + ind w7 := by
            simp only [ind, List.count_cons, List.count_nil, beq_iff_eq]; omega
          have hpair : ∀ x y : G, x ≠ y → ind x + ind y ≤ 1 := by
            intro x y hxy; dsimp only [ind]; split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hxy
            · omega
            · omega
            · omega
          have p12 := hpair w1 w2 h12; have p23 := hpair w2 w3 h23
          have p34 := hpair w3 w4 h34; have p45 := hpair w4 w5 h45
          have p56 := hpair w5 w6 h56; have p67 := hpair w6 w7 h67
          have p71 := hpair w7 w1 (Ne.symm h17)
          rw [hcnt]; omega
        have hca3 : ca [w1, w2, w3, w4, w5, w6, w7] ≤ 3 := hmax3 a
        have hcb3 : cb [w1, w2, w3, w4, w5, w6, w7] ≤ 3 := hmax3 b
        have hcc3 : cc [w1, w2, w3, w4, w5, w6, w7] ≤ 3 := hmax3 c
        -- Thus (ca, cb, cc) ∈ {(1,3,3), (3,1,3), (3,3,1)}!
        -- In ALL 3 cases, the unique count-1 generator appears once, and the other 6 entries strictly alternate,
        -- so rotating the count-1 generator to the front gives z * x * y * x * y * x * y = 1 → C_4!
        have hrot7 : ∀ u1 u2 u3 u4 u5 u6 u7 : G, u1 * u1 = 1 →
            u1 * u2 * u3 * u4 * u5 * u6 * u7 = 1 → u2 * u3 * u4 * u5 * u6 * u7 * u1 = 1 := by
          intro u1 u2 u3 u4 u5 u6 u7 hu1 h
          calc u2 * u3 * u4 * u5 * u6 * u7 * u1 = u1 * (u1 * u2 * u3 * u4 * u5 * u6 * u7) * u1 := by
                  have : u1 * (u1 * u2 * u3 * u4 * u5 * u6 * u7) * u1 =
                      (u1 * u1) * u2 * u3 * u4 * u5 * u6 * u7 * u1 := by group
                  rw [this, hu1, one_mul]
            _ = 1 := by rw [h, mul_one, hu1]
        have hkill7 : ∀ x y z : G, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
            (z = a ∨ z = b ∨ z = c) → x ≠ y → x ≠ z → y ≠ z →
            z * x * y * x * y * x * y ≠ 1 := by
          intro x y z hx hy hz hxy hxz hyz h7
          apply hno4
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl <;>
            first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz | skip
          · exact inv3_no_c7_331_of_no_c4 ha hb hc ha1 hc1 hac h7
          · exact cayley3Inv_swap_bc ha hb hc (inv3_no_c7_331_of_no_c4 ha hc hb ha1 hb1 hab h7)
          · exact cayley3Inv_swap_ab ha hb hc (inv3_no_c7_331_of_no_c4 hb ha hc hb1 hc1 hbc h7)
          · exact cayley3Inv_rot ha hb hc (inv3_no_c7_331_of_no_c4 hb hc ha hb1 ha1 hab.symm h7)
          · exact cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha
              (inv3_no_c7_331_of_no_c4 hc ha hb hc1 hb1 hbc.symm h7))
          · exact cayley3Inv_rot ha hb hc (cayley3Inv_rot hb hc ha
              (cayley3Inv_swap_bc hc ha hb (inv3_no_c7_331_of_no_c4 hc hb ha hc1 ha1 hac.symm h7)))
        -- Helper: if a cyclically reduced length-7 word has exactly ONE occurrence of `z`,
        -- rotating `z` to the front yields `z * x * y * x * y * x * y = 1`!
        have hprod_flat : w1 * w2 * w3 * w4 * w5 * w6 * w7 = 1 := by
          simpa [wordProd, mul_assoc] using hprod
        have h1_once : ∀ (z x y : G), (z = a ∨ z = b ∨ z = c) → (x = a ∨ x = b ∨ x = c) →
            (y = a ∨ y = b ∨ y = c) → z ≠ x → z ≠ y → x ≠ y →
            [w1, w2, w3, w4, w5, w6, w7].count z = 1 → False := by
          intro z x y hz hx hy hzx hzy hxy hcntz
          have hother : ∀ v ∈ [w1, w2, w3, w4, w5, w6, w7], v ≠ z → v = x ∨ v = y := by
            intro v hv hvz
            rcases hz with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
              first | exact absurd rfl hzx | skip <;>
              rcases hy with rfl | rfl | rfl <;>
              first | exact absurd rfl hzy | exact absurd rfl hxy | skip <;>
              rcases (hmem v hv) with rfl | rfl | rfl <;>
              first | exact absurd rfl hvz | exact Or.inl rfl | exact Or.inr rfl
          -- Rotate so z is first; remaining 6 elements lie in {x, y} and alternate!
          have h12 := hred.2.1; have h23 := hred.2.2.2.1; have h34 := hred.2.2.2.2.2.1
          have h45 := hred.2.2.2.2.2.2.2.1; have h56 := hred.2.2.2.2.2.2.2.2.2.1
          have h67 := hred.2.2.2.2.2.2.2.2.2.2.2.1
          have hbase : ∀ u1 u2 u3 u4 u5 u6 : G,
              (u1 = x ∨ u1 = y) → (u2 = x ∨ u2 = y) → (u3 = x ∨ u3 = y) →
              (u4 = x ∨ u4 = y) → (u5 = x ∨ u5 = y) → (u6 = x ∨ u6 = y) →
              u1 ≠ u2 → u2 ≠ u3 → u3 ≠ u4 → u4 ≠ u5 → u5 ≠ u6 →
              z * u1 * u2 * u3 * u4 * u5 * u6 = 1 → False := by
            intro u1 u2 u3 u4 u5 u6 hu1 hu2 hu3 hu4 hu5 hu6 a12 a23 a34 a45 a56 heq
            rcases hu1 with h1 | h1
            · have h2 : u2 = y := hu2.resolve_left (fun h => a12 (h1.trans h.symm))
              have h3 : u3 = x := hu3.resolve_right (fun h => a23 (h2.trans h.symm))
              have h4 : u4 = y := hu4.resolve_left (fun h => a34 (h3.trans h.symm))
              have h5 : u5 = x := hu5.resolve_right (fun h => a45 (h4.trans h.symm))
              have h6 : u6 = y := hu6.resolve_left (fun h => a56 (h5.trans h.symm))
              rw [h1, h2, h3, h4, h5, h6] at heq
              exact hkill7 x y z hx hy hz hxy hzx.symm hzy.symm heq
            · have h2 : u2 = x := hu2.resolve_right (fun h => a12 (h1.trans h.symm))
              have h3 : u3 = y := hu3.resolve_left (fun h => a23 (h2.trans h.symm))
              have h4 : u4 = x := hu4.resolve_right (fun h => a34 (h3.trans h.symm))
              have h5 : u5 = y := hu5.resolve_left (fun h => a45 (h4.trans h.symm))
              have h6 : u6 = x := hu6.resolve_right (fun h => a56 (h5.trans h.symm))
              rw [h1, h2, h3, h4, h5, h6] at heq
              exact hkill7 y x z hy hx hz hxy.symm hzy.symm hzx.symm heq
          have hsq : ∀ v ∈ [w1, w2, w3, w4, w5, w6, w7], v * v = 1 := by
            intro v hv; rcases hmem v hv with rfl | rfl | rfl <;> assumption
          simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcntz
          by_cases e1 : w1 = z
          · subst e1
            have ne2 : w2 ≠ w1 := h12.symm
            have ne3 : w3 ≠ w1 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
            have ne4 : w4 ≠ w1 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
            have ne5 : w5 ≠ w1 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
            have ne6 : w6 ≠ w1 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
            have ne7 : w7 ≠ w1 := h17.symm
            exact hbase w2 w3 w4 w5 w6 w7
              (hother w2 (by simp) ne2) (hother w3 (by simp) ne3) (hother w4 (by simp) ne4)
              (hother w5 (by simp) ne5) (hother w6 (by simp) ne6) (hother w7 (by simp) ne7)
              h23 h34 h45 h56 h67 hprod_flat
          · by_cases e2 : w2 = z
            · subst e2
              have ne1 : w1 ≠ w2 := h12; have ne3 : w3 ≠ w2 := h23.symm
              have ne4 : w4 ≠ w2 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
              have ne5 : w5 ≠ w2 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
              have ne6 : w6 ≠ w2 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
              have ne7 : w7 ≠ w2 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
              exact hbase w3 w4 w5 w6 w7 w1
                (hother w3 (by simp) ne3) (hother w4 (by simp) ne4) (hother w5 (by simp) ne5)
                (hother w6 (by simp) ne6) (hother w7 (by simp) ne7) (hother w1 (by simp) ne1)
                h34 h45 h56 h67 h17.symm (hrot7 _ _ _ _ _ _ _ (hsq w1 (by simp)) hprod_flat)
            · by_cases e3 : w3 = z
              · subst e3
                have ne1 : w1 ≠ w3 := e1; have ne2 : w2 ≠ w3 := h23; have ne4 : w4 ≠ w3 := h34.symm
                have ne5 : w5 ≠ w3 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
                have ne6 : w6 ≠ w3 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
                have ne7 : w7 ≠ w3 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
                exact hbase w4 w5 w6 w7 w1 w2
                  (hother w4 (by simp) ne4) (hother w5 (by simp) ne5) (hother w6 (by simp) ne6)
                  (hother w7 (by simp) ne7) (hother w1 (by simp) ne1) (hother w2 (by simp) ne2)
                  h45 h56 h67 h17.symm h12
                  (hrot7 _ _ _ _ _ _ _ (hsq w2 (by simp)) (hrot7 _ _ _ _ _ _ _ (hsq w1 (by simp)) hprod_flat))
              · by_cases e4 : w4 = z
                · subst e4
                  have ne1 : w1 ≠ w4 := e1; have ne2 : w2 ≠ w4 := e2; have ne3 : w3 ≠ w4 := h34
                  have ne5 : w5 ≠ w4 := h45.symm
                  have ne6 : w6 ≠ w4 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
                  have ne7 : w7 ≠ w4 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
                  exact hbase w5 w6 w7 w1 w2 w3
                    (hother w5 (by simp) ne5) (hother w6 (by simp) ne6) (hother w7 (by simp) ne7)
                    (hother w1 (by simp) ne1) (hother w2 (by simp) ne2) (hother w3 (by simp) ne3)
                    h56 h67 h17.symm h12 h23
                    (hrot7 _ _ _ _ _ _ _ (hsq w3 (by simp))
                      (hrot7 _ _ _ _ _ _ _ (hsq w2 (by simp))
                        (hrot7 _ _ _ _ _ _ _ (hsq w1 (by simp)) hprod_flat)))
                · by_cases e5 : w5 = z
                  · subst e5
                    have ne1 : w1 ≠ w5 := e1; have ne2 : w2 ≠ w5 := e2; have ne3 : w3 ≠ w5 := e3
                    have ne4 : w4 ≠ w5 := h45; have ne6 : w6 ≠ w5 := h56.symm
                    have ne7 : w7 ≠ w5 := by intro h; rw [h] at hcntz; simp only [if_pos rfl] at hcntz; omega
                    exact hbase w6 w7 w1 w2 w3 w4
                      (hother w6 (by simp) ne6) (hother w7 (by simp) ne7) (hother w1 (by simp) ne1)
                      (hother w2 (by simp) ne2) (hother w3 (by simp) ne3) (hother w4 (by simp) ne4)
                      h67 h17.symm h12 h23 h34
                      (hrot7 _ _ _ _ _ _ _ (hsq w4 (by simp))
                        (hrot7 _ _ _ _ _ _ _ (hsq w3 (by simp))
                          (hrot7 _ _ _ _ _ _ _ (hsq w2 (by simp))
                            (hrot7 _ _ _ _ _ _ _ (hsq w1 (by simp)) hprod_flat))))
                  · by_cases e6 : w6 = z
                    · subst e6
                      have ne1 : w1 ≠ w6 := e1; have ne2 : w2 ≠ w6 := e2; have ne3 : w3 ≠ w6 := e3
                      have ne4 : w4 ≠ w6 := e4; have ne5 : w5 ≠ w6 := h56; have ne7 : w7 ≠ w6 := h67.symm
                      exact hbase w7 w1 w2 w3 w4 w5
                        (hother w7 (by simp) ne7) (hother w1 (by simp) ne1) (hother w2 (by simp) ne2)
                        (hother w3 (by simp) ne3) (hother w4 (by simp) ne4) (hother w5 (by simp) ne5)
                        h17.symm h12 h23 h34 h45
                        (hrot7 _ _ _ _ _ _ _ (hsq w5 (by simp))
                          (hrot7 _ _ _ _ _ _ _ (hsq w4 (by simp))
                            (hrot7 _ _ _ _ _ _ _ (hsq w3 (by simp))
                              (hrot7 _ _ _ _ _ _ _ (hsq w2 (by simp))
                                (hrot7 _ _ _ _ _ _ _ (hsq w1 (by simp)) hprod_flat)))))
                    · have e7 : w7 = z := by by_contra h7; simp only [if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg h7] at hcntz; omega
                      subst e7
                      exact hbase w1 w2 w3 w4 w5 w6
                        (hother w1 (by simp) e1) (hother w2 (by simp) e2) (hother w3 (by simp) e3)
                        (hother w4 (by simp) e4) (hother w5 (by simp) e5) (hother w6 (by simp) e6)
                        h12 h23 h34 h45 h56
                        (hrot7 _ _ _ _ _ _ _ (hsq w6 (by simp))
                          (hrot7 _ _ _ _ _ _ _ (hsq w5 (by simp))
                            (hrot7 _ _ _ _ _ _ _ (hsq w4 (by simp))
                              (hrot7 _ _ _ _ _ _ _ (hsq w3 (by simp))
                                (hrot7 _ _ _ _ _ _ _ (hsq w2 (by simp))
                                  (hrot7 _ _ _ _ _ _ _ (hsq w1 (by simp)) hprod_flat))))))
        have hcase : ca [w1, w2, w3, w4, w5, w6, w7] = 1 ∨
                     cb [w1, w2, w3, w4, w5, w6, w7] = 1 ∨
                     cc [w1, w2, w3, w4, w5, w6, w7] = 1 := by omega
        rcases hcase with h1 | h1 | h1
        · exact h1_once a b c (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hab hac hbc h1
        · exact h1_once b a c (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) hab.symm hbc hac h1
        · exact h1_once c a b (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) hac.symm hbc.symm hab h1

/-- Clean version: if `W_{a,b;c}` fails to be a simple `C_16` (with no `C_4, C_8`), then
EITHER `(a * b * c)^2 = 1` OR `c * (a * b) * c = a * b`! -/
theorem metabelian_w16_collision_dichotomy {G : Type*} [Group G]
    (hmet : IsMetabelian G) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hno4 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 4)
    (hno8 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 8)
    (hno16 : ¬ HasCycleLen (cayley3Inv a b c ha hb hc) 16) :
    (a * b * c) * (a * b * c) = 1 ∨ c * (a * b) * c = a * b := by
  have hg6 := inv3_girthGe6_of_no_c4_c8 ha hb hc ha1 hb1 hc1 hab hac hbc hno4 hno8
  have hno7 := metabelian_inv3_no_len7 hmet ha hb hc ha1 hb1 hc1 hab hac hbc hno4 hno8
  let w : List G := [a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c]
  have hw_red : Reduced3Inv a b c w := by
    have hba : b ≠ a := hab.symm; have hca : c ≠ a := hac.symm; have hcb : c ≠ b := hbc.symm; dsimp only [w, Reduced3Inv]; repeat (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | assumption | refine ⟨?_, ?_⟩)
  have hw_cyc : ∀ x y, w.getLast? = some x → w.head? = some y → x ≠ y := by
    intro x y hx hy; simp [w] at hx hy; subst hx; subst hy; exact hac.symm
  have hw_prod : wordProd w = 1 := metabelian_w16_eq_one hmet ha hb hc
  obtain ⟨i, hi⟩ := inv3_len16_collision_reduces_to_len6 ha hb hc hg6 hno7 hno8 w rfl
    hw_red hw_cyc hw_prod hno16
  -- Helper lemmas to eliminate the 16 length-6 subwords cleanly:
  have hkill_c_babab : c = b * a * b * a * b → False := fun h =>
    hno8 (inv3_dihedral_len6_c8 ha hb hc hab hac hbc hg6 h)
  have hkill_c_ababa : c = a * b * a * b * a → False := fun h =>
    hno8 (cayley3Inv_swap_ab ha hb hc (inv3_dihedral_len6_c8 hb ha hc hab.symm hbc hac
      (fun u h1 h5 hr => hg6 u h1 h5 (by
        clear h1 h5
        induction u with
        | nil => trivial
        | cons x xs ih =>
            cases xs with
            | nil => simp only [Reduced3Inv] at hr ⊢; tauto
            | cons y ys => simp only [Reduced3Inv] at hr ⊢; exact ⟨by tauto, hr.2.1, ih hr.2.2⟩)) h))
  have hkill_short : ∀ u : List G, 1 ≤ u.length → u.length ≤ 5 → Reduced3Inv a b c u →
      wordProd u = 1 → False := fun u h1 h5 hr hp => hg6 u h1 h5 hr hp
  have hfrom_bacbac : (b * a * c) * (b * a * c) = 1 → (a * b * c) * (a * b * c) = 1 := by
    intro h
    -- (b*a*c)*(b*a*c) = 1 => a*(b*a*c*b*a*c)*a = 1 => (a*b*a*c*b*a*c*a) = 1; better:
    -- invert (b*a*c)^2 = 1 => (c*a*b)^2 = 1 => conjugate by c: (a*b*c)^2 = 1!
    have hcab : (c * a * b) * (c * a * b) = 1 := by
      have hi1 : (b * a * c) * (c * a * b) = 1 := by
        have s1 : b * a * c * (c * a * b) = b * a * (c * c) * a * b := by group
        rw [s1, hc, mul_one]
        have s2 : b * a * a * b = b * (a * a) * b := by group
        rw [s2, ha, mul_one, hb]
      calc (c * a * b) * (c * a * b)
          = (c * a * b) * (c * a * b) * ((b * a * c) * (b * a * c)) := by rw [h, mul_one]
        _ = (c * a * b) * ((c * a * b) * (b * a * c)) * (b * a * c) := by group
        _ = 1 := by
            have hi2 : (c * a * b) * (b * a * c) = 1 := by
              have s1 : c * a * b * (b * a * c) = c * a * (b * b) * a * c := by group
              rw [s1, hb, mul_one]
              have s2 : c * a * a * c = c * (a * a) * c := by group
              rw [s2, ha, mul_one, hc]
            rw [hi2, mul_one, hi2]
    calc (a * b * c) * (a * b * c) = c * ((c * a * b) * (c * a * b)) * c := by
            have : c * ((c * a * b) * (c * a * b)) * c = (c * c) * a * b * c * a * b * c := by group
            rw [this, hc, one_mul]; group
      _ = 1 := by rw [hcab, mul_one, hc]
  have hfrom_cbacab : c * b * a * c * a * b = 1 → c * (a * b) * c = a * b := by
    intro h
    calc c * (a * b) * c = (c * a * b * c) * 1 := by group
      _ = (c * a * b * c) * ((c * b * a * c) * (a * b)) := by rw [show c * b * a * c * (a * b) = 1 by simpa [mul_assoc] using h]
      _ = ((c * a * b * c) * (c * b * a * c)) * (a * b) := by group
      _ = a * b := by
          have hinv2 : (c * a * b * c) * (c * b * a * c) = 1 := by
            have s1 : c * a * b * c * (c * b * a * c) = c * a * b * (c * c) * b * a * c := by group
            rw [s1, hc, mul_one]
            have s2 : c * a * b * b * a * c = c * a * (b * b) * a * c := by group
            rw [s2, hb, mul_one]
            have s3 : c * a * a * c = c * (a * a) * c := by group
            rw [s3, ha, mul_one, hc]
          rw [hinv2, one_mul]
  fin_cases i <;>
    simp only [w, List.cons_append, List.nil_append, List.drop, List.take,
      wordProd, mul_one] at hi
  · -- i=0: ababca -> a*b*a*b*c*a = 1 => b*a*b*c = 1 (len 4!)
    exfalso; apply hkill_short [b, a, b, c] (by simp) (by simp)
      ⟨Or.inr (Or.inl rfl), hab.symm, Or.inl rfl, hab, Or.inr (Or.inl rfl), hbc, Or.inr (Or.inr rfl)⟩
    simp only [wordProd, mul_one]
    calc b * (a * (b * c)) = a * (a * (b * (a * (b * (c * a))))) * a := by
            have : a * (a * (b * (a * (b * (c * a))))) * a = (a * a) * b * a * b * c * (a * a) := by group
            rw [this, ha, one_mul, mul_one]; group
      _ = 1 := by rw [hi, mul_one, ha]
  · -- i=1: babcab -> b*a*b*c*a*b = 1 => a*b*c*a = 1 (len 4? No: b cancels -> a*b*c*a = 1 -> b*c = 1!)
    exfalso; apply hkill_short [b, c] (by simp) (by simp)
      ⟨Or.inr (Or.inl rfl), hbc, Or.inr (Or.inr rfl)⟩
    simp only [wordProd, mul_one]
    calc b * c = a * (b * (b * (a * (b * (c * (a * b))))) * b) * a := by
            have s1 : a * (b * (b * (a * (b * (c * (a * b))))) * b) * a =
                a * (b * b) * a * b * c * a * (b * b) * a := by group
            rw [s1]; simp only [hb, mul_one]
            have s2 : a * a * b * c * a * a = (a * a) * b * c * (a * a) := by group
            rw [s2, ha, one_mul, mul_one]
      _ = 1 := by rw [hi, mul_one, hb, mul_one, ha]
  · -- i=2: abcabc -> (abc)^2 = 1!
    left; simpa [mul_assoc] using hi
  · -- i=3: bcabcb -> b*c*a*b*c*b = 1 => c*a*b*c = 1 => a*b = 1!
    exfalso; apply hkill_short [a, b] (by simp) (by simp)
      ⟨Or.inl rfl, hab, Or.inr (Or.inl rfl)⟩
    simp only [wordProd, mul_one]
    calc a * b = c * (b * (b * (c * (a * (b * (c * b))))) * b) * c := by
            have s1 : c * (b * (b * (c * (a * (b * (c * b))))) * b) * c =
                c * (b * b) * c * a * b * c * (b * b) * c := by group
            rw [s1]; simp only [hb, mul_one]
            have s2 : c * c * a * b * c * c = (c * c) * a * b * (c * c) := by group
            rw [s2, hc, one_mul, mul_one]
      _ = 1 := by rw [hi, mul_one, hb, mul_one, hc]
  · -- i=4: cabcba -> c*a*b*c*b*a = 1 => c*(ab)*c = a*b!
    right
    have h1 : c * b * a * c * a * b = 1 := by
      have hi1 : (c * a * b * c * b * a) * (a * b * c * b * a * c) = 1 := by
        have s1 : c * a * b * c * b * a * (a * b * c * b * a * c) =
            c * a * b * c * b * (a * a) * b * c * b * a * c := by group
        rw [s1, ha, mul_one]
        have s2 : c * a * b * c * b * b * c * b * a * c = c * a * b * c * (b * b) * c * b * a * c := by group
        rw [s2, hb, mul_one]
        have s3 : c * a * b * c * c * b * a * c = c * a * b * (c * c) * b * a * c := by group
        rw [s3, hc, mul_one]
        have s4 : c * a * b * b * a * c = c * a * (b * b) * a * c := by group
        rw [s4, hb, mul_one]
        have s5 : c * a * a * c = c * (a * a) * c := by group
        rw [s5, ha, mul_one, hc]
      have h2 : a * b * c * b * a * c = 1 := by
        have : c * (a * (b * (c * (b * a)))) = c * a * b * c * b * a := by group
        rw [this] at hi; rw [hi, one_mul] at hi1; exact hi1
      calc c * b * a * c * a * b = (b * a) * (a * b * c * b * a * c) * (a * b) := by
              have s1 : (b * a) * (a * b * c * b * a * c) * (a * b) =
                  b * (a * a) * b * c * b * a * c * a * b := by group
              rw [s1, ha, mul_one]
              have s2 : b * b * c * b * a * c * a * b = (b * b) * c * b * a * c * a * b := by group
              rw [s2, hb, one_mul]
        _ = 1 := by
            rw [h2, mul_one]
            have s1 : b * a * (a * b) = b * (a * a) * b := by group
            rw [s1, ha, mul_one, hb]
    exact hfrom_cbacab h1
  · -- i=5: abcbab -> c = babab!
    exfalso; apply hkill_c_babab
    have : a * b * c * b * a * b = 1 := by simpa [mul_assoc] using hi
    calc c = (b * a) * (a * b * c * b * a * b) * (b * a * b) := by
            have s1 : (b * a) * (a * b * c * b * a * b) * (b * a * b) =
                b * (a * a) * b * c * b * a * (b * b) * a * b := by group
            rw [s1]; simp only [ha, hb, mul_one, one_mul]
            calc c = c * (b * b) := by rw [hb, mul_one]
              _ = c * (b * (a * a) * b) := by rw [ha, mul_one]
              _ = c * b * a * a * b := by group
      _ = b * a * b * a * b := by rw [this, mul_one]; group
  · -- i=6: bcbaba -> c = babab!
    exfalso; apply hkill_c_babab
    have : b * c * b * a * b * a = 1 := by simpa [mul_assoc] using hi
    calc c = b * (b * c * b * a * b * a) * (a * b * a * b) := by
            have s1 : b * (b * c * b * a * b * a) * (a * b * a * b) =
                (b * b) * c * b * a * b * (a * a) * b * a * b := by group
            rw [s1, hb, ha, one_mul, mul_one]
            have s2 : c * b * a * b * b * a * b = c * b * a * (b * b) * a * b := by group
            rw [s2, hb, mul_one]
            have s3 : c * b * a * a * b = c * b * (a * a) * b := by group
            rw [s3, ha, mul_one, mul_assoc, hb, mul_one]
      _ = b * a * b * a * b := by rw [this, mul_one]; group
  · -- i=7: cbabac -> b*a*b*a = 1 (len 4!)
    exfalso; apply hkill_short [b, a, b, a] (by simp) (by simp)
      ⟨Or.inr (Or.inl rfl), hab.symm, Or.inl rfl, hab, Or.inr (Or.inl rfl), hab.symm, Or.inl rfl⟩
    simp only [wordProd, mul_one]
    calc b * (a * (b * a)) = c * (c * (b * (a * (b * (a * c))))) * c := by
            have : c * (c * (b * (a * (b * (a * c))))) * c = (c * c) * b * a * b * a * (c * c) := by group
            rw [this, hc, one_mul, mul_one]; group
      _ = 1 := by rw [hi, mul_one, hc]
  · -- i=8: babacb -> b cancels -> a*b*a*c = 1 (len 4!)
    exfalso; apply hkill_short [a, b, a, c] (by simp) (by simp)
      ⟨Or.inl rfl, hab, Or.inr (Or.inl rfl), hab.symm, Or.inl rfl, hac, Or.inr (Or.inr rfl)⟩
    simp only [wordProd, mul_one]
    calc a * (b * (a * c)) = b * (b * (a * (b * (a * (c * b))))) * b := by
            have : b * (b * (a * (b * (a * (c * b))))) * b = (b * b) * a * b * a * c * (b * b) := by group
            rw [this, hb, one_mul, mul_one]; group
      _ = 1 := by rw [hi, mul_one, hb]
  · -- i=9: abacba -> a cancels -> b*a*c*b = 1 -> a*c = 1!
    exfalso; apply hkill_short [a, c] (by simp) (by simp)
      ⟨Or.inl rfl, hac, Or.inr (Or.inr rfl)⟩
    simp only [wordProd, mul_one]
    calc a * c = b * (a * (a * (b * (a * (c * (b * a))))) * a) * b := by
            have s1 : b * (a * (a * (b * (a * (c * (b * a))))) * a) * b =
                b * (a * a) * b * a * c * b * (a * a) * b := by group
            rw [s1]; simp only [ha, mul_one]
            have s2 : b * b * a * c * b * b = (b * b) * a * c * (b * b) := by group
            rw [s2, hb, one_mul, mul_one]
      _ = 1 := by rw [hi, mul_one, ha, mul_one, hb]
  · -- i=10: bacbac -> (bac)^2 = 1 => (abc)^2 = 1!
    left; exact hfrom_bacbac (by simpa [mul_assoc] using hi)
  · -- i=11: acbaca -> a cancels -> c*b*a*c = 1 -> b*a = 1!
    exfalso; apply hkill_short [b, a] (by simp) (by simp)
      ⟨Or.inr (Or.inl rfl), hab.symm, Or.inl rfl⟩
    simp only [wordProd, mul_one]
    calc b * a = c * (a * (a * (c * (b * (a * (c * a))))) * a) * c := by
            have s1 : c * (a * (a * (c * (b * (a * (c * a))))) * a) * c =
                c * (a * a) * c * b * a * c * (a * a) * c := by group
            rw [s1]; simp only [ha, mul_one]
            have s2 : c * c * b * a * c * c = (c * c) * b * a * (c * c) := by group
            rw [s2, hc, one_mul, mul_one]
      _ = 1 := by rw [hi, mul_one, ha, mul_one, hc]
  · -- i=12: cbacab -> c*(ab)*c = a*b!
    right; exact hfrom_cbacab (by simpa [mul_assoc] using hi)
  · -- i=13: bacaba -> c = ababa!
    exfalso; apply hkill_c_ababa
    have : b * a * c * a * b * a = 1 := by simpa [mul_assoc] using hi
    calc c = (a * b) * (b * a * c * a * b * a) * (a * b * a) := by
            have s1 : (a * b) * (b * a * c * a * b * a) * (a * b * a) =
                a * (b * b) * a * c * a * b * (a * a) * b * a := by group
            rw [s1]; simp only [hb, ha, mul_one, one_mul]
            calc c = c * (a * a) := by rw [ha, mul_one]
              _ = c * (a * (b * b) * a) := by rw [hb, mul_one]
              _ = c * a * b * b * a := by group
      _ = a * b * a * b * a := by rw [this, mul_one]; group
  · -- i=14: acabab -> c = ababa!
    exfalso; apply hkill_c_ababa
    have : a * c * a * b * a * b = 1 := by simpa [mul_assoc] using hi
    calc c = a * (a * c * a * b * a * b) * (b * a * b * a) := by
            have s1 : a * (a * c * a * b * a * b) * (b * a * b * a) =
                (a * a) * c * a * b * a * (b * b) * a * b * a := by group
            rw [s1, ha, hb, one_mul, mul_one]
            have s2 : c * a * b * a * a * b * a = c * a * b * (a * a) * b * a := by group
            rw [s2, ha, mul_one]
            have s3 : c * a * b * b * a = c * a * (b * b) * a := by group
            rw [s3, hb, mul_one, mul_assoc, ha, mul_one]
      _ = a * b * a * b * a := by rw [this, mul_one]; group
  · -- i=15: cababc -> a*b*a*b = 1 (len 4!)
    exfalso; apply hkill_short [a, b, a, b] (by simp) (by simp)
      ⟨Or.inl rfl, hab, Or.inr (Or.inl rfl), hab.symm, Or.inl rfl, hab, Or.inr (Or.inl rfl)⟩
    simp only [wordProd, mul_one]
    calc a * (b * (a * b)) = c * (c * (a * (b * (a * (b * c))))) * c := by
            have : c * (c * (a * (b * (a * (b * c))))) * c = (c * c) * a * b * a * b * (c * c) := by group
            rw [this, hc, one_mul, mul_one]; group
      _ = 1 := by rw [hi, mul_one, hc]

/-- **MASTER THEOREM 1 (`metabelian_three_involution_unconditional_hasPower`)**:
For EVERY metabelian group `G` (finite or infinite, ZERO girth assumption!) and EVERY
three distinct involutions `a, b, c ∈ G \ {1}`, the cubic Cayley graph `cayley3Inv a b c`
unconditionally contains a simple cycle of length `4`, `8`, or `16` (`HasPow2Cycle`). -/
theorem metabelian_three_involution_unconditional_hasPower {G : Type*} [Group G]
    (hmet : IsMetabelian G) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasPow2Cycle (cayley3Inv a b c ha hb hc) := by
  by_cases h4 : HasCycleLen (cayley3Inv a b c ha hb hc) 4
  · exact hasPow2Cycle_of_c4 h4
  by_cases h8 : HasCycleLen (cayley3Inv a b c ha hb hc) 8
  · exact hasPow2Cycle_of_c8 h8
  by_cases h16 : HasCycleLen (cayley3Inv a b c ha hb hc) 16
  · exact hasPow2Cycle_of_c16 h16
  -- Apply dichotomy to (a, b, c) and rotated (b, c, a)!
  have h1 := metabelian_w16_collision_dichotomy hmet ha hb hc ha1 hb1 hc1 hab hac hbc h4 h8 h16
  have h4' : ¬ HasCycleLen (cayley3Inv b c a hb hc ha) 4 := fun h => h4 (cayley3Inv_rot ha hb hc h)
  have h8' : ¬ HasCycleLen (cayley3Inv b c a hb hc ha) 8 := fun h => h8 (cayley3Inv_rot ha hb hc h)
  have h16' : ¬ HasCycleLen (cayley3Inv b c a hb hc ha) 16 := fun h => h16 (cayley3Inv_rot ha hb hc h)
  have h2 := metabelian_w16_collision_dichotomy hmet hb hc ha hb1 hc1 ha1 hbc hab.symm hac.symm h4' h8' h16'
  rcases h1 with hgd1 | hcomm1
  · exact inv3_genDih_unconditional_hasPower ha hb hc ha1 hb1 hc1 hab hac hbc hgd1
  · rcases h2 with hgd2 | hcomm2
    · have hgd' := inv3_genDih_unconditional_hasPower hb hc ha hb1 hc1 ha1 hbc hab.symm hac.symm hgd2
      rcases hgd' with ⟨L, hL, hcL⟩
      exact ⟨L, hL, cayley3Inv_rot ha hb hc hcL⟩
    · have hg6 := inv3_girthGe6_of_no_c4_c8 ha hb hc ha1 hb1 hc1 hab hac hbc h4 h8
      exact absurd (inv3_central_product_c8 ha hb hc hab hbc hg6 hcomm1 hcomm2) h8

/-- **COROLLARY 1A (`nilpotent_class3_three_involution_hasPower`)**:
Every nilpotent group of class ≤ 3 (where `⁅⁅x, y⁆, ⁅z, w⁆⁆ = 1`) is metabelian,
so every 3-involution Cayley graph of a nilpotent class-≤ 3 group unconditionally has `C_4`, `C_8`, or `C_16`. -/
theorem nilpotent_class3_three_involution_hasPower {G : Type*} [Group G]
    (hcls3 : ∀ x y z w : G, ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 1) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasPow2Cycle (cayley3Inv a b c ha hb hc) := by
  have hmet : IsMetabelian G := by
    intro u v hu hv
    -- commutator G is generated by commutators ⁅x, y⁆; every pair of generators commutes by hcls3
    have hgen : ∀ g₁ g₂ : G, (∃ x y : G, ⁅x, y⁆ = g₁) → (∃ z w : G, ⁅z, w⁆ = g₂) → g₁ * g₂ = g₂ * g₁ := by
      rintro _ _ ⟨x, y, rfl⟩ ⟨z, w, rfl⟩
      have h := hcls3 x y z w
      rw [commutatorElement_def] at h
      exact eq_of_mul_inv_eq_one (by
        calc ⁅x, y⁆ * ⁅z, w⁆ * (⁅z, w⁆ * ⁅x, y⁆)⁻¹
            = ⁅x, y⁆ * ⁅z, w⁆ * ⁅x, y⁆⁻¹ * ⁅z, w⁆⁻¹ := by group
          _ = 1 := h)
    -- Use Subgroup.closure_induction on hu and hv
    have hcomm_def : commutator G = Subgroup.closure {g : G | ∃ x y : G, ⁅x, y⁆ = g} := by
      rw [commutator_eq_closure]; rfl
    rw [hcomm_def] at hu hv
    refine Subgroup.closure_induction (p := fun u _ => u * v = v * u) ?_ ?_ ?_ ?_ hu
    · intro g₁ hg₁
      refine Subgroup.closure_induction (p := fun v _ => g₁ * v = v * g₁) ?_ ?_ ?_ ?_ hv
      · intro g₂ hg₂; exact hgen g₁ g₂ hg₁ hg₂
      · simp
      · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
      · intro x _ hx; exact (Commute.inv_right hx).eq
    · simp
    · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    · intro x _ hx; exact (Commute.inv_left hx).eq
  exact metabelian_three_involution_unconditional_hasPower hmet ha hb hc ha1 hb1 hc1 hab hac hbc

end E64Wave10Agent10
