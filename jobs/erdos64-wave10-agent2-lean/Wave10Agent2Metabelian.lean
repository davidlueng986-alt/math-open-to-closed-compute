/-
Wave 10 Free Agent #2 — Erdős Problem #64 (Erdős–Gyárfás Conjecture)
Complete Unconditional Closure of All 3-Involution Metabelian Cubic Cayley Graphs
(Zero Girth Assumption, Finite or Infinite Groups) + 1-Involution Universal Involution Law & W32.

Pinned Lean 4.36.0, Mathlib fc4f59e5, -DwarningAsError=true,
strictly kernel-checked, standard Lean axioms only.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

set_option linter.unusedSimpArgs false

namespace E64Wave10Agent2

/-- A simple cycle of length `L ≥ 3` in a simple graph `G`. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V, Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- Erdős–Gyárfás property: existence of a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycle G (2 ^ k)

/-- A group `G` is metabelian if every two commutators commute (equivalently `G'' = 1`). -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ a b c d : G,
    (a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹) =
    (c * d * c⁻¹ * d⁻¹) * (a * b * a⁻¹ * b⁻¹)

/-- 3-involution cubic Cayley graph `Cay(G, {a, b, c})`. -/
def cayley3Inv {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) : SimpleGraph G where
  Adj x y := x⁻¹ * y = a ∨ x⁻¹ * y = b ∨ x⁻¹ * y = c
  symm x y h := by
    have hinv : ∀ s : G, s * s = 1 → x⁻¹ * y = s → y⁻¹ * x = s := by
      intro s hs hxy
      have h1 : x * s = y := by rw [← hxy]; group
      calc y⁻¹ * x = (x * s)⁻¹ * x := by rw [h1]
        _ = s⁻¹ := by group
        _ = s := inv_eq_of_mul_eq_one_right hs
    rcases h with h | h | h
    · exact Or.inl (hinv a ha2 h)
    · exact Or.inr (Or.inl (hinv b hb2 h))
    · exact Or.inr (Or.inr (hinv c hc2 h))
  loopless := ⟨fun x h => by
    simp only [inv_mul_cancel] at h
    rcases h with h | h | h
    · exact ha_ne h.symm
    · exact hb_ne h.symm
    · exact hc_ne h.symm⟩

/-- 1-involution cubic Cayley graph `Cay(G, {a, a⁻¹, b})` with `b^2 = 1`. -/
def cayley1Inv {G : Type*} [Group G] {a b : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hb2 : b * b = 1) : SimpleGraph G where
  Adj x y := x⁻¹ * y = a ∨ x⁻¹ * y = a⁻¹ ∨ x⁻¹ * y = b
  symm x y h := by
    rcases h with h | h | h
    · right; left
      have h1 : x * a = y := by rw [← h]; group
      rw [← h1]; group
    · left
      have h1 : x * a⁻¹ = y := by rw [← h]; group
      rw [← h1]; group
    · right; right
      have h1 : x * b = y := by rw [← h]; group
      calc y⁻¹ * x = (x * b)⁻¹ * x := by rw [h1]
        _ = b⁻¹ := by group
        _ = b := inv_eq_of_mul_eq_one_right hb2
  loopless := ⟨fun x h => by
    simp only [inv_mul_cancel] at h
    rcases h with h | h | h
    · exact ha_ne h.symm
    · exact ha_ne (inv_eq_one.mp h.symm)
    · exact hb_ne h.symm⟩

-- ============================================================================
-- Section 1: Power-of-Two Cycle Bridges
-- ============================================================================

theorem hasPow2Cycle_of_c4 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 4) :
    HasPow2Cycle G := ⟨2, le_rfl, h⟩

theorem hasPow2Cycle_of_c8 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 8) :
    HasPow2Cycle G := ⟨3, by omega, h⟩

theorem hasPow2Cycle_of_c16 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 16) :
    HasPow2Cycle G := ⟨4, by omega, h⟩

theorem hasPow2Cycle_of_c32 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 32) :
    HasPow2Cycle G := ⟨5, by omega, h⟩

-- ============================================================================
-- Section 2: Universal 3-Involution Word-to-Cycle Engine (C4 & C8)
-- ============================================================================

private lemma sq_mul {G : Type*} [Group G] {s : G} (hs : s * s = 1) (x : G) :
    s * (s * x) = x := by
  rw [← mul_assoc, hs, one_mul]

private lemma inv3_eq_of_mul_eq_one {G : Type*} [Group G] {x y : G}
    (hx2 : x * x = 1) (hxy : x * y = 1) : x = y := by
  have h1 := congrArg (x * ·) hxy
  simpa only [mul_assoc, hx2, sq_mul hx2, one_mul, mul_one] using h1.symm

private def vec8 {G : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : G) (i : Fin 8) : G :=
  match i.val with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7

/-- Any cyclically non-backtracking length-4 word in `{a, b, c}` equal to `1` yields a simple `C_4`. -/
theorem inv3_cayley_c4_of_word4 {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    {s0 s1 s2 s3 : G}
    (hs0 : s0 = a ∨ s0 = b ∨ s0 = c) (hs1 : s1 = a ∨ s1 = b ∨ s1 = c)
    (hs2 : s2 = a ∨ s2 = b ∨ s2 = c) (hs3 : s3 = a ∨ s3 = b ∨ s3 = c)
    (h01 : s0 ≠ s1) (h12 : s1 ≠ s2) (h23 : s2 ≠ s3) (h30 : s3 ≠ s0)
    (hprod : s0 * s1 * s2 * s3 = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
  have hs_ne : ∀ s, (s = a ∨ s = b ∨ s = c) → s ≠ 1 := by
    rintro s (rfl | rfl | rfl) <;> assumption
  have hs_sq : ∀ s, (s = a ∨ s = b ∨ s = c) → s * s = 1 := by
    rintro s (rfl | rfl | rfl) <;> assumption
  have h0_ne := hs_ne s0 hs0; have h1_ne := hs_ne s1 hs1
  have h2_ne := hs_ne s2 hs2; have h3_ne := hs_ne s3 hs3
  have h0_sq := hs_sq s0 hs0; have h1_sq := hs_sq s1 hs1
  let f : Fin 4 → G := fun i => match i.val with
    | 0 => 1 | 1 => s0 | 2 => s0 * s1 | _ => s0 * s1 * s2
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    have hmul_ne : ∀ x y, x * x = 1 → x ≠ y → x * y ≠ 1 := fun x y hx hne h =>
      hne (inv3_eq_of_mul_eq_one hx h)
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    all_goals try rfl
    · exact False.elim (h0_ne hij.symm)
    · exact False.elim (hmul_ne s0 s1 h0_sq h01 hij.symm)
    · have : s3 = 1 := by simpa only [one_mul, hprod] using (congrArg (· * s3) hij).symm
      exact False.elim (h3_ne this)
    · exact False.elim (h0_ne hij)
    · have : s1 = 1 := by simpa only [mul_assoc, h0_sq, sq_mul h0_sq, one_mul, mul_one] using (congrArg (s0 * ·) hij).symm
      exact False.elim (h1_ne this)
    · have : s1 * s2 = 1 := by simpa only [mul_assoc, h0_sq, sq_mul h0_sq, one_mul, mul_one] using (congrArg (s0 * ·) hij).symm
      exact False.elim (hmul_ne s1 s2 h1_sq h12 this)
    · exact False.elim (hmul_ne s0 s1 h0_sq h01 hij)
    · have : s1 = 1 := by simpa only [mul_assoc, h0_sq, sq_mul h0_sq, one_mul, mul_one] using congrArg (s0 * ·) hij
      exact False.elim (h1_ne this)
    · have : s2 = 1 := by simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel] using (congrArg ((s0 * s1)⁻¹ * ·) hij).symm
      exact False.elim (h2_ne this)
    · have : s3 = 1 := by simpa only [one_mul, hprod] using congrArg (· * s3) hij
      exact False.elim (h3_ne this)
    · have : s1 * s2 = 1 := by simpa only [mul_assoc, h0_sq, sq_mul h0_sq, one_mul, mul_one] using congrArg (s0 * ·) hij
      exact False.elim (hmul_ne s1 s2 h1_sq h12 this)
    · have : s2 = 1 := by simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel] using congrArg ((s0 * s1)⁻¹ * ·) hij
      exact False.elim (h2_ne this)
  · intro i
    fin_cases i <;> simp only [f, cayley3Inv]
    · simpa only [inv_one, one_mul] using hs0
    · have : s0⁻¹ * (s0 * s1) = s1 := by group
      rw [this]; exact hs1
    · have : (s0 * s1)⁻¹ * (s0 * s1 * s2) = s2 := by group
      rw [this]; exact hs2
    · have : (s0 * s1 * s2)⁻¹ * 1 = s3 := by
        rw [eq_inv_of_mul_eq_one_left hprod, inv_inv, mul_one]
      rw [this]; exact hs3

theorem inv3_c4_of_abab {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 :=
  inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
    hab hab.symm hab hab.symm h

theorem inv3_c4_of_abac {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (_hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 :=
  inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
    hab hab.symm hac hac.symm h

theorem inv3_c4_of_abcb {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * c * b = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 :=
  inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    hab hbc hbc.symm hab.symm h

theorem inv3_c4_of_abc_eq_one {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
  have habc : a * b = c := by simpa only [mul_assoc, hc2, sq_mul hc2, mul_one, one_mul] using congrArg (· * c) h
  have habab : a * b * a * b = 1 := by
    calc a * b * a * b = (a * b) * (a * b) := by group
      _ = c * c := by rw [habc]
      _ = 1 := hc2
  exact inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 habab

/-- Universal Length-8 Lemma: ANY cyclically non-backtracking length-8 word in `{a, b, c}`
    whose product is `1` unconditionally produces a simple `C_4` or simple `C_8`. -/
theorem inv3_cayley_c4_or_c8_of_word8 {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (w : Fin 8 → G)
    (hw_mem : ∀ i : Fin 8, w i = a ∨ w i = b ∨ w i = c)
    (hw_nb : ∀ i : Fin 8, w i ≠ w ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩)
    (hprod : w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6 * w 7 = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  let f : Fin 8 → G := fun i => match i.val with
    | 0 => 1
    | 1 => w 0
    | 2 => w 0 * w 1
    | 3 => w 0 * w 1 * w 2
    | 4 => w 0 * w 1 * w 2 * w 3
    | 5 => w 0 * w 1 * w 2 * w 3 * w 4
    | 6 => w 0 * w 1 * w 2 * w 3 * w 4 * w 5
    | _ => w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6
  by_cases hinj : Function.Injective f
  · right
    refine ⟨by omega, f, hinj, ?_⟩
    intro i
    fin_cases i <;> simp only [f, cayley3Inv]
    · simpa only [inv_one, one_mul] using hw_mem 0
    · have : (w 0)⁻¹ * (w 0 * w 1) = w 1 := by group
      rw [this]; exact hw_mem 1
    · have : (w 0 * w 1)⁻¹ * (w 0 * w 1 * w 2) = w 2 := by group
      rw [this]; exact hw_mem 2
    · have : (w 0 * w 1 * w 2)⁻¹ * (w 0 * w 1 * w 2 * w 3) = w 3 := by group
      rw [this]; exact hw_mem 3
    · have : (w 0 * w 1 * w 2 * w 3)⁻¹ * (w 0 * w 1 * w 2 * w 3 * w 4) = w 4 := by group
      rw [this]; exact hw_mem 4
    · have : (w 0 * w 1 * w 2 * w 3 * w 4)⁻¹ * (w 0 * w 1 * w 2 * w 3 * w 4 * w 5) = w 5 := by group
      rw [this]; exact hw_mem 5
    · have : (w 0 * w 1 * w 2 * w 3 * w 4 * w 5)⁻¹ * (w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6) = w 6 := by group
      rw [this]; exact hw_mem 6
    · have : (w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6)⁻¹ * 1 = w 7 := by
        rw [eq_inv_of_mul_eq_one_left hprod, inv_inv, mul_one]
      rw [this]; exact hw_mem 7
  · left
    have hne : ∀ s, (s = a ∨ s = b ∨ s = c) → s ≠ 1 := by
      rintro s (rfl | rfl | rfl) <;> assumption
    have hsq : ∀ s, (s = a ∨ s = b ∨ s = c) → s * s = 1 := by
      rintro s (rfl | rfl | rfl) <;> assumption
    have hlen1 : ∀ i : Fin 8, w i = 1 → False := fun i h => hne (w i) (hw_mem i) h
    have hlen2 : ∀ i : Fin 8, w i * w ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ = 1 → False := fun i h =>
      hw_nb i (inv3_eq_of_mul_eq_one (hsq (w i) (hw_mem i)) h)
    have hlen3 : ∀ {x y z : G},
        (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) →
        x ≠ y → y ≠ z → x * y * z = 1 →
        HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
      intro x y z hx hy hz hxy hyz hxyz
      by_cases hxz : x = z
      · subst hxz
        have hy1 : y = 1 := by simpa only [mul_assoc, hsq x hx, sq_mul (hsq x hx), one_mul, mul_one] using congrArg (fun t => x * t * x) hxyz
        exact False.elim (hne y hy hy1)
      · have hxy_eq_z : x * y = z := by simpa only [mul_assoc, hsq z hz, sq_mul (hsq z hz), mul_one, one_mul] using congrArg (· * z) hxyz
        have hxyxy : x * y * x * y = 1 := by
          calc x * y * x * y = (x * y) * (x * y) := by group
            _ = z * z := by rw [hxy_eq_z]
            _ = 1 := hsq z hz
        exact inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
          hx hy hx hy hxy hxy.symm hxy hxy.symm hxyxy
    have hlen4 : ∀ {s0 s1 s2 s3 : G},
        (s0 = a ∨ s0 = b ∨ s0 = c) → (s1 = a ∨ s1 = b ∨ s1 = c) →
        (s2 = a ∨ s2 = b ∨ s2 = c) → (s3 = a ∨ s3 = b ∨ s3 = c) →
        s0 ≠ s1 → s1 ≠ s2 → s2 ≠ s3 → s0 * s1 * s2 * s3 = 1 →
        HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
      intro s0 s1 s2 s3 hs0 hs1 hs2 hs3 h01 h12 h23 h4
      by_cases h30 : s3 = s0
      · subst h30
        have h12_eq : s1 * s2 = 1 := by simpa only [mul_assoc, hsq s3 hs3, sq_mul (hsq s3 hs3), one_mul, mul_one] using congrArg (fun t => s3 * t * s3) h4
        exact False.elim (h12 (inv3_eq_of_mul_eq_one (hsq s1 hs1) h12_eq))
      · exact inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
          hs0 hs1 hs2 hs3 h01 h12 h23 h30 h4
    have ⟨i, j, hij, hne_ij⟩ : ∃ i j : Fin 8, f i = f j ∧ i ≠ j := by
      apply Classical.byContradiction
      intro h
      exact hinj (fun i j hij => Classical.byContradiction fun hne => h ⟨i, j, hij, hne⟩)
    have ⟨p, q, hpq, heq⟩ : ∃ p q : Fin 8, p.val < q.val ∧ f p = f q := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    have hsub1 : ∀ {u v : G}, u = u * v → v = 1 := fun h => by
      simpa only [inv_mul_cancel, inv_mul_cancel_left] using (congrArg (u⁻¹ * ·) h).symm
    have hcomp : ∀ {u v : G}, u * v = 1 → v * u = 1 := fun h => by
      simpa only [mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] using congrArg (fun t => u⁻¹ * t * u) h
    fin_cases p <;> fin_cases q <;> simp only [f] at heq hpq
    all_goals try omega
    · exact False.elim (hlen1 0 heq.symm)
    · exact False.elim (hlen2 0 heq.symm)
    · exact hlen3 (hw_mem 0) (hw_mem 1) (hw_mem 2) (hw_nb 0) (hw_nb 1) heq.symm
    · exact hlen4 (hw_mem 0) (hw_mem 1) (hw_mem 2) (hw_mem 3) (hw_nb 0) (hw_nb 1) (hw_nb 2) heq.symm
    · have h567 : w 5 * w 6 * w 7 = 1 := by
        have h1 : (w 0 * w 1 * w 2 * w 3 * w 4) * (w 5 * w 6 * w 7) = 1 := by simpa only [mul_assoc] using hprod
        rw [← heq, one_mul] at h1; simpa only [mul_assoc] using h1
      exact hlen3 (hw_mem 5) (hw_mem 6) (hw_mem 7) (hw_nb 5) (hw_nb 6) h567
    · have h67 : w 6 * w 7 = 1 := by
        have h1 : (w 0 * w 1 * w 2 * w 3 * w 4 * w 5) * (w 6 * w 7) = 1 := by simpa only [mul_assoc] using hprod
        rw [← heq, one_mul] at h1; exact h1
      exact False.elim (hlen2 6 h67)
    · have h7 : w 7 = 1 := by rw [← heq, one_mul] at hprod; exact hprod
      exact False.elim (hlen1 7 h7)
    · exact False.elim (hlen1 1 (hsub1 heq))
    · exact False.elim (hlen2 1 (hsub1 (by simpa only [mul_assoc] using heq)))
    · exact hlen3 (hw_mem 1) (hw_mem 2) (hw_mem 3) (hw_nb 1) (hw_nb 2) (by simpa only [mul_assoc] using hsub1 (by simpa only [mul_assoc] using heq))
    · exact hlen4 (hw_mem 1) (hw_mem 2) (hw_mem 3) (hw_mem 4) (hw_nb 1) (hw_nb 2) (hw_nb 3) (by simpa only [mul_assoc] using hsub1 (by simpa only [mul_assoc] using heq))
    · have h670 : w 6 * w 7 * w 0 = 1 := by
        have h1 : w 0 * (w 6 * w 7) = 1 := by rw [heq]; simpa only [mul_assoc] using hprod
        simpa only [mul_assoc] using hcomp h1
      exact hlen3 (hw_mem 6) (hw_mem 7) (hw_mem 0) (hw_nb 6) (hw_nb 7) h670
    · exact False.elim (hlen2 7 (hcomp (by rw [heq]; exact hprod)))
    · exact False.elim (hlen1 2 (hsub1 heq))
    · exact False.elim (hlen2 2 (hsub1 (by simpa only [mul_assoc] using heq)))
    · exact hlen3 (hw_mem 2) (hw_mem 3) (hw_mem 4) (hw_nb 2) (hw_nb 3) (by simpa only [mul_assoc] using hsub1 (by simpa only [mul_assoc] using heq))
    · exact hlen4 (hw_mem 2) (hw_mem 3) (hw_mem 4) (hw_mem 5) (hw_nb 2) (hw_nb 3) (hw_nb 4) (by simpa only [mul_assoc] using hsub1 (by simpa only [mul_assoc] using heq))
    · have h701 : w 7 * w 0 * w 1 = 1 := by
        have h1 : (w 0 * w 1) * w 7 = 1 := by rw [heq]; exact hprod
        simpa only [mul_assoc] using hcomp h1
      exact hlen3 (hw_mem 7) (hw_mem 0) (hw_mem 1) (hw_nb 7) (hw_nb 0) h701
    · exact False.elim (hlen1 3 (hsub1 heq))
    · exact False.elim (hlen2 3 (hsub1 (by simpa only [mul_assoc] using heq)))
    · exact hlen3 (hw_mem 3) (hw_mem 4) (hw_mem 5) (hw_nb 3) (hw_nb 4) (by simpa only [mul_assoc] using hsub1 (by simpa only [mul_assoc] using heq))
    · exact hlen4 (hw_mem 3) (hw_mem 4) (hw_mem 5) (hw_mem 6) (hw_nb 3) (hw_nb 4) (hw_nb 5) (by simpa only [mul_assoc] using hsub1 (by simpa only [mul_assoc] using heq))
    · exact False.elim (hlen1 4 (hsub1 heq))
    · exact False.elim (hlen2 4 (hsub1 (by simpa only [mul_assoc] using heq)))
    · exact hlen3 (hw_mem 4) (hw_mem 5) (hw_mem 6) (hw_nb 4) (hw_nb 5) (by simpa only [mul_assoc] using hsub1 (by simpa only [mul_assoc] using heq))
    · exact False.elim (hlen1 5 (hsub1 heq))
    · exact False.elim (hlen2 5 (hsub1 (by simpa only [mul_assoc] using heq)))
    · exact False.elim (hlen1 6 (hsub1 heq))

theorem inv3_cayley_c4_or_c8_of_order4 {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    {x y : G} (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hxy : x ≠ y)
    (hord : x * y * x * y * x * y * x * y = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  let w : Fin 8 → G := fun i => if i.val % 2 = 0 then x else y
  apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 w
  · intro i; fin_cases i <;> simp only [w] <;> assumption
  · intro i; fin_cases i <;> simp only [w]
    all_goals first | exact hxy | exact hxy.symm
  · simpa only [w] using hord

-- ============================================================================
-- Section 3: Exact Elimination of All Subword Collision Classes of W_c
-- ============================================================================

theorem metabelian_w16_eq_one {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) :
    a * b * a * b * c * a * b * c * b * a * b * a * c * b * a * c = 1 := by
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have hcomm := hmeta a b c (a * b)
  simp only [mul_inv_rev, ha_inv, hb_inv, hc_inv, mul_assoc, ha2, hb2, hc2,
    sq_mul ha2, sq_mul hb2, sq_mul hc2, one_mul, mul_one] at hcomm
  simpa only [mul_assoc, ha2, hb2, hc2, sq_mul ha2, sq_mul hb2, sq_mul hc2, mul_one, one_mul] using
    congrArg (· * (b * a * c * b * a * c)) hcomm

private lemma inv3_c4_or_c8_of_ababc {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have hc_eq : a * b * a * b = c := by simpa only [mul_assoc, hc2, sq_mul hc2, mul_one, one_mul] using congrArg (· * c) h
  have hord : a * b * a * b * a * b * a * b = 1 := by
    calc a * b * a * b * a * b * a * b = (a * b * a * b) * (a * b * a * b) := by group
      _ = c * c := by rw [hc_eq]
      _ = 1 := hc2
  exact inv3_cayley_c4_or_c8_of_order4 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hab hord

private lemma inv3_c4_of_abcac {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * c * a * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
  have hab_eq : a * b = c * a * c := by
    simpa only [mul_assoc, ha2, hc2, sq_mul ha2, sq_mul hc2, mul_one, one_mul] using congrArg (· * (c * a * c)) h
  have habab : a * b * a * b = 1 := by
    calc a * b * a * b = (a * b) * (a * b) := by group
      _ = (c * a * c) * (c * a * c) := by rw [hab_eq]
      _ = 1 := by simp only [mul_assoc, hc2, ha2, sq_mul hc2, sq_mul ha2, one_mul]
  exact inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 habab

private lemma inv3_c4_or_c8_of_abcbc {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * c * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have ha_eq : b * c * b * c = a := by simpa only [mul_assoc, ha2, sq_mul ha2, mul_one, one_mul] using congrArg (a * ·) h
  have hord : b * c * b * c * b * c * b * c = 1 := by
    calc b * c * b * c * b * c * b * c = (b * c * b * c) * (b * c * b * c) := by group
      _ = a * a := by rw [ha_eq]
      _ = 1 := ha2
  exact inv3_cayley_c4_or_c8_of_order4 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc hord

theorem inv3_c4_or_c8_of_ababac {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * a * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have hc_eq : c = a * b * a * b * a := by simpa only [mul_assoc, hc2, sq_mul hc2, mul_one, one_mul] using (congrArg (· * c) h).symm
  have hw8 : a * b * c * b * a * c * a * c = 1 := by
    rw [hc_eq]; simp only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, one_mul]
  apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b c b a c a c)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · simpa only [vec8] using hw8

private lemma inv3_c4_or_c8_of_ababcb {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * c * b = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have hc_eq : c = b * a * b * a * b := by
    simpa only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, mul_one, one_mul] using
      congrArg (fun x => b * a * b * a * x * b) h
  have hw8 : b * a * c * a * b * c * b * c = 1 := by
    rw [hc_eq]; simp only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, one_mul]
  apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 b a c a b c b c)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · simpa only [vec8] using hw8

-- Generalized Dihedral Closure for `(a*b*c)^2 = 1` via `D16 = abababcacababcbc`:
private def d16_let {G : Type*} (a b c : G) (i : Fin 16) : G :=
  match i.val with
  | 0 => a | 1 => b | 2 => a | 3 => b
  | 4 => a | 5 => b | 6 => c | 7 => a
  | 8 => c | 9 => a | 10 => b | 11 => a
  | 12 => b | 13 => c | 14 => b | _ => c

private def d16_sub {G : Type*} [Group G] (a b c : G) (s : Fin 16) : ℕ → G
  | 0 => 1
  | n + 1 => d16_sub a b c s n * d16_let a b c ⟨(s.val + n) % 16, Nat.mod_lt _ (by omega)⟩

private def PD16 {G : Type*} [Group G] (a b c : G) (i : Fin 16) : G :=
  d16_sub a b c ⟨0, by omega⟩ i.val

private lemma d16_sub_add {G : Type*} [Group G] (a b c : G) (s : Fin 16) (m n : ℕ) :
    d16_sub a b c s (m + n) =
      d16_sub a b c s m * d16_sub a b c ⟨(s.val + m) % 16, Nat.mod_lt _ (by omega)⟩ n := by
  induction n with
  | zero => simp [d16_sub]
  | succ n ih =>
    rw [← Nat.add_assoc, d16_sub, ih, d16_sub, mul_assoc]
    congr 2; ext; simp [Nat.add_assoc, Nat.add_mod]

private lemma d16_let_mem {G : Type*} (a b c : G) (i : Fin 16) :
    d16_let a b c i = a ∨ d16_let a b c i = b ∨ d16_let a b c i = c := by
  fin_cases i <;> simp only [d16_let]
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private lemma d16_let_nb {G : Type*} {a b c : G} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i : Fin 16) :
    d16_let a b c i ≠ d16_let a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases i <;> simp only [d16_let]
  all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm

/-- When `(a * b * c)^2 = 1`, `E = ⟨a * b, a * c⟩` is abelian and `D16 = abababcacababcbc = 1`
    unconditionally forces a simple `C_4`, `C_8`, or `C_16` (sharp at `B(Z_23; {0,1,5})`). -/
theorem inv3_c4_c8_or_c16_of_abcabc {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * c * a * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 16 := by
  have ha_i : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_i : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_i : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  -- Key commutation: x = a*b and y = a*c commute!
  have hcab : c * a * b = b * a * c := by
    have h2 : c * a * b * c * b * a = 1 := by
      simpa only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, one_mul, mul_one] using
        congrArg (fun t => b * a * t * b * a) h
    simpa only [mul_assoc, ha2, hb2, hc2, sq_mul ha2, sq_mul hb2, sq_mul hc2, one_mul, mul_one] using
      congrArg (· * (b * a * c)) h2
  have hxy : Commute (a * b) (a * c) := by
    show (a * b) * (a * c) = (a * c) * (a * b)
    calc (a * b) * (a * c) = a * (b * a * c) := by group
      _ = a * (c * a * b) := by rw [← hcab]
      _ = (a * c) * (a * b) := by group
  -- Every 2-letter product s*t commutes with x = a*b!
  have hpair_comm : ∀ s t : G, (s = a ∨ s = b ∨ s = c) → (t = a ∨ t = b ∨ t = c) →
      Commute (s * t) (a * b) := by
    intro s t hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · rw [ha2]; exact Commute.one_left _
    · exact Commute.refl _
    · exact hxy.symm
    · have : b * a = (a * b)⁻¹ := by simp only [mul_inv_rev, ha_i, hb_i]
      rw [this]; exact (Commute.refl _).inv_left
    · rw [hb2]; exact Commute.one_left _
    · have : b * c = (a * b)⁻¹ * (a * c) := by
        simp only [mul_inv_rev, ha_i, hb_i, mul_assoc, ha2, sq_mul ha2, one_mul]
      rw [this]; exact (Commute.refl _).inv_left.mul_left hxy.symm
    · have : c * a = (a * c)⁻¹ := by simp only [mul_inv_rev, ha_i, hc_i]
      rw [this]; exact hxy.symm.inv_left
    · have : c * b = (a * c)⁻¹ * (a * b) := by
        simp only [mul_inv_rev, ha_i, hc_i, mul_assoc, ha2, sq_mul ha2, one_mul]
      rw [this]; exact hxy.symm.inv_left.mul_left (Commute.refl _)
    · rw [hc2]; exact Commute.one_left _
  -- Hence every even-length subword of d16 commutes with x = a*b!
  have heven_comm : ∀ (s : Fin 16) (k : ℕ), Commute (d16_sub a b c s (2 * k)) (a * b) := by
    intro s k
    induction k with
    | zero => simp [d16_sub]
    | succ k ih =>
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k, d16_sub_add]
      apply ih.mul_left
      simp only [d16_sub, one_mul]
      exact hpair_comm _ _ (d16_let_mem a b c _) (d16_let_mem a b c _)
  -- Therefore ANY odd-length subword = 1 forces a*b = b*a, i.e. C_4!
  have hodd_c4 : ∀ (s : Fin 16) (k : ℕ), d16_sub a b c s (2 * k + 1) = 1 →
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
    intro s k hodd
    rw [d16_sub] at hodd
    have hcomm_let : Commute (d16_let a b c ⟨(s.val + 2 * k) % 16, Nat.mod_lt _ (by omega)⟩) (a * b) := by
      have hinv_eq : d16_let a b c ⟨(s.val + 2 * k) % 16, Nat.mod_lt _ (by omega)⟩ =
          (d16_sub a b c s (2 * k))⁻¹ := eq_inv_of_mul_eq_one_right hodd
      rw [hinv_eq]
      exact (heven_comm s k).inv_left
    have habab : a * b * a * b = 1 := by
      rcases d16_let_mem a b c ⟨(s.val + 2 * k) % 16, Nat.mod_lt _ (by omega)⟩ with hlet | hlet | hlet
      · rw [hlet] at hcomm_let
        have h1 : b = a * b * a := by
          simpa only [mul_assoc, ha2, sq_mul ha2, one_mul] using hcomm_let.eq
        simpa only [mul_assoc, hb2, sq_mul hb2, one_mul] using congrArg (· * b) h1.symm
      · rw [hlet] at hcomm_let
        have h1 : b * a * b = a := by
          simpa only [mul_assoc, hb2, sq_mul hb2, mul_one] using hcomm_let.eq
        simpa only [mul_assoc, ha2, sq_mul ha2, one_mul] using congrArg (a * ·) h1
      · rw [hlet] at hcomm_let
        have h1 : c * a * b = a * b * c := by simpa only [mul_assoc] using hcomm_let.eq
        have h2 : a * b * c = b * a * c := h1.symm.trans hcab
        have h3 : a * b = b * a := mul_right_cancel h2
        calc a * b * a * b = (a * b) * (b * a) := by rw [← h3]; group
          _ = 1 := by simp only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, one_mul]
    exact inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 habab
  -- Express any even-length word via x = a*b and y = a*c:
  let x := a * b; let y := a * c
  have hba : b * a = x⁻¹ := by simp only [x, mul_inv_rev, ha_i, hb_i]
  have hca : c * a = y⁻¹ := by simp only [y, mul_inv_rev, ha_i, hc_i]
  have hbc_xy : b * c = x⁻¹ * y := by simp only [x, y, mul_inv_rev, ha_i, hb_i, mul_assoc, sq_mul ha2]
  have hcb_xy : c * b = y⁻¹ * x := by simp only [x, y, mul_inv_rev, ha_i, hc_i, mul_assoc, sq_mul ha2]
  have hxy_eq : x * y = y * x := hxy.eq
  have hxy_inv : x * y⁻¹ = y⁻¹ * x := hxy.inv_right.eq
  have hxinv_y : x⁻¹ * y = y * x⁻¹ := hxy.inv_left.eq
  have hxinv_yinv : x⁻¹ * y⁻¹ = y⁻¹ * x⁻¹ := hxy.inv_left.inv_right.eq
  -- Helper: given an explicit 2-letter-grouped expression in x, y equal to 1, discharge all 11 targets!
  have h_abab : x * x = 1 → HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := fun hx2 =>
    inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [x, mul_assoc] using hx2)
  have h_acac : y * y = 1 → HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := fun hy2 =>
    inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
      (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
      hac hac.symm hac hac.symm (by simpa only [y, mul_assoc] using hy2)
  have h_bcbc : (x⁻¹ * y) * (x⁻¹ * y) = 1 → HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := fun hb2' =>
    inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      hbc hbc.symm hbc hbc.symm (by simpa only [← hbc_xy, mul_assoc] using hb2')
  have h_abac : x * y = 1 → HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := fun h1 =>
    inv3_c4_of_abac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [x, y, mul_assoc] using h1)
  have h_abcb : x * (y⁻¹ * x) = 1 → HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := fun h1 =>
    inv3_c4_of_abcb ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [x, ← hcb_xy, mul_assoc] using h1)
  have h_acbc : y * (x⁻¹ * y) = 1 → HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := fun h1 =>
    inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
      (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      hac hbc.symm hbc hac.symm (by simpa only [y, ← hbc_xy, mul_assoc] using h1)
  have h_w8_12 : x * x * y * (x⁻¹ * y) = 1 →
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := fun h1 => by
    apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b a b a c b c)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
    · simpa only [vec8, x, y, ← hbc_xy, mul_assoc] using h1
  have h_w8_21 : x * (y⁻¹ * x) * y * y = 1 →
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := fun h1 => by
    apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b c b a c a c)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
    · simpa only [vec8, x, y, ← hcb_xy, mul_assoc] using h1
  have h_w8_3m2 : x * x * y⁻¹ * (y⁻¹ * x) = 1 →
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := fun h1 => by
    apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b a b c a c b)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
    · simpa only [vec8, x, y, ← hca, ← hcb_xy, mul_assoc] using h1
  have h_w8_3m1 : x * (y⁻¹ * x) * (y⁻¹ * x) * y = 1 →
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := fun h1 => by
    apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b c b c b a c)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
    · simpa only [vec8, x, y, ← hcb_xy, mul_assoc] using h1
  have h_w8_30 : x * x * (y⁻¹ * x) * y = 1 →
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
      HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := fun h1 => by
    apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b a b c b a c)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i <;> simp only [vec8]
      all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
    · simpa only [vec8, x, y, ← hcb_xy, mul_assoc] using h1
  -- D16 = 1!
  have hD : d16_sub a b c ⟨0, by omega⟩ 16 = 1 := by
    have h0 : d16_sub a b c ⟨0, by omega⟩ 16 =
        (a * b) * (a * b) * (a * b) * (c * a) * (c * a) * (b * a) * (b * c) * (b * c) := by
      simp only [d16_sub, d16_let, one_mul, mul_assoc]
    rw [h0, hca, hba, hbc_xy]
    show x * x * x * y⁻¹ * y⁻¹ * x⁻¹ * (x⁻¹ * y) * (x⁻¹ * y) = 1
    calc x * x * x * y⁻¹ * y⁻¹ * x⁻¹ * (x⁻¹ * y) * (x⁻¹ * y)
        = (x * x * x) * (y⁻¹ * y⁻¹) * (x⁻¹ * x⁻¹) * (y * x⁻¹) * y := by group
      _ = (x * x * x) * (y⁻¹ * y⁻¹) * (x⁻¹ * x⁻¹) * (x⁻¹ * y) * y := by rw [← hxinv_y]
      _ = (x * x * x) * (y⁻¹ * y⁻¹) * (x⁻¹ * x⁻¹ * x⁻¹) * (y * y) := by group
      _ = (x * x * x) * ((y⁻¹ * y⁻¹) * (x⁻¹ * x⁻¹ * x⁻¹)) * (y * y) := by group
      _ = (x * x * x) * ((x⁻¹ * x⁻¹ * x⁻¹) * (y⁻¹ * y⁻¹)) * (y * y) := by
          rw [(hxy.pow_left 3).inv_left.pow_right 2 |>.inv_right.eq.symm]
      _ = 1 := by group
  by_cases hinj : Function.Injective (PD16 a b c)
  · right; right
    refine ⟨by omega, PD16 a b c, hinj, ?_⟩
    intro i
    have hstep : (PD16 a b c i)⁻¹ * PD16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ =
        d16_let a b c i := by
      by_cases hi : i.val < 15
      · have hmod : (i.val + 1) % 16 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [PD16, hmod, d16_sub, zero_add]
        have : (⟨i.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        rw [this]; group
      · have hi15 : i = ⟨15, by omega⟩ := Fin.ext (by omega)
        subst hi15; simp only [PD16]
        have h16 : d16_sub a b c ⟨0, by omega⟩ 15 * d16_let a b c ⟨15, by omega⟩ = 1 := hD
        rw [eq_inv_of_mul_eq_one_left h16, inv_inv]; simp only [d16_sub, mul_one]
    change (PD16 a b c i)⁻¹ * PD16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ = a ∨
           (PD16 a b c i)⁻¹ * PD16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ = b ∨
           (PD16 a b c i)⁻¹ * PD16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ = c
    rw [hstep]; exact d16_let_mem a b c i
  · have ⟨i, j, hij, hne_ij⟩ : ∃ i j : Fin 16, PD16 a b c i = PD16 a b c j ∧ i ≠ j := by
      apply Classical.byContradiction; intro h0
      exact hinj (fun i j hij => Classical.byContradiction fun hne => h0 ⟨i, j, hij, hne⟩)
    have ⟨p, q, hpq, heq⟩ : ∃ p q : Fin 16, p.val < q.val ∧ PD16 a b c p = PD16 a b c q := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with h0 | h0
      · exact ⟨i, j, h0, hij⟩
      · exact ⟨j, i, h0, hij.symm⟩
    have ⟨s, L, hL1, hL8, hsub⟩ : ∃ s : Fin 16, ∃ L : ℕ, 1 ≤ L ∧ L ≤ 8 ∧ d16_sub a b c s L = 1 := by
      by_cases hle : q.val - p.val ≤ 8
      · refine ⟨p, q.val - p.val, by omega, hle, ?_⟩
        have hsplit : q.val = p.val + (q.val - p.val) := by omega
        have h1 : PD16 a b c q = PD16 a b c p * d16_sub a b c p (q.val - p.val) := by
          simp only [PD16]; conv_lhs => rw [hsplit]
          rw [d16_sub_add]; congr 2; ext; simp [Nat.mod_eq_of_lt p.isLt]
        rw [← heq] at h1
        simpa only [inv_mul_cancel, inv_mul_cancel_left] using (congrArg ((PD16 a b c p)⁻¹ * ·) h1).symm
      · refine ⟨q, 16 - (q.val - p.val), by omega, by omega, ?_⟩
        have hsplit1 : 16 = q.val + (16 - q.val) := by omega
        have h1 : PD16 a b c q * d16_sub a b c q (16 - q.val) = 1 := by
          simp only [PD16]
          have h2 := d16_sub_add a b c ⟨0, by omega⟩ q.val (16 - q.val)
          rw [← hsplit1, hD] at h2
          have hqmod : (⟨(0 + q.val) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = q :=
            Fin.ext (by simp [Nat.mod_eq_of_lt q.isLt])
          rw [hqmod] at h2; exact h2.symm
        rw [← heq] at h1
        have h2 : d16_sub a b c q (16 - q.val) * PD16 a b c p = 1 := by
          simpa only [mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] using
            congrArg (fun t => (PD16 a b c p)⁻¹ * t * PD16 a b c p) h1
        have hsplit2 : 16 - (q.val - p.val) = (16 - q.val) + p.val := by omega
        rw [hsplit2, d16_sub_add]
        have hmod : (⟨(q.val + (16 - q.val)) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = ⟨0, by omega⟩ :=
          Fin.ext (by omega)
        rw [hmod]; exact h2
    have hsq : ∀ t, (t = a ∨ t = b ∨ t = c) → t * t = 1 := by rintro t (rfl | rfl | rfl) <;> assumption
    -- Helper to reduce any commuting word equation in x, y to our 11 targets
    have hcomm_xy : ∀ m n : ℤ, x ^ m * y ^ n = y ^ n * x ^ m := fun m n =>
      (hxy.zpow_left m).zpow_right n |>.eq
    have h_of_zpow : ∀ (dx dy : ℤ), x ^ dx * y ^ dy = 1 →
        ((dx = 0 ∧ dy = 2) ∨ (dx = 0 ∧ dy = -2) ∨
         (dx = 1 ∧ dy = -2) ∨ (dx = -1 ∧ dy = 2) ∨
         (dx = 1 ∧ dy = 1) ∨ (dx = -1 ∧ dy = -1) ∨
         (dx = 1 ∧ dy = 2) ∨ (dx = -1 ∧ dy = -2) ∨
         (dx = 2 ∧ dy = -2) ∨ (dx = -2 ∧ dy = 2) ∨
         (dx = 2 ∧ dy = -1) ∨ (dx = -2 ∧ dy = 1) ∨
         (dx = 2 ∧ dy = 0) ∨ (dx = -2 ∧ dy = 0) ∨
         (dx = 2 ∧ dy = 1) ∨ (dx = -2 ∧ dy = -1) ∨
         (dx = 3 ∧ dy = -2) ∨ (dx = -3 ∧ dy = 2) ∨
         (dx = 3 ∧ dy = -1) ∨ (dx = -3 ∧ dy = 1) ∨
         (dx = 3 ∧ dy = 0) ∨ (dx = -3 ∧ dy = 0)) →
        HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
        HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
      intro dx dy hpow hcase
      have hneg : x ^ (-dx) * y ^ (-dy) = 1 := by
        have h1 : (x ^ dx * y ^ dy)⁻¹ = 1 := by rw [hpow, inv_one]
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, ← hcomm_xy (-dx) (-dy)] at h1
        exact h1
      have hnorm : ∀ {d e : ℤ}, x ^ d * y ^ e = 1 →
          ((d = 0 ∧ e = 2) ∨ (d = 1 ∧ e = -2) ∨ (d = 1 ∧ e = 1) ∨ (d = 1 ∧ e = 2) ∨
           (d = 2 ∧ e = -2) ∨ (d = 2 ∧ e = -1) ∨ (d = 2 ∧ e = 0) ∨ (d = 2 ∧ e = 1) ∨
           (d = 3 ∧ e = -2) ∨ (d = 3 ∧ e = -1) ∨ (d = 3 ∧ e = 0)) →
          HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
          HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
        intro d e hde hc
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                       ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; apply h_acac; simpa only [zpow_zero, one_mul, zpow_two] using hde
        · left; apply h_acbc
          have h1 : (x * (y⁻¹ * y⁻¹))⁻¹ = 1 := by
            simpa only [zpow_one, zpow_neg, zpow_two, mul_inv_rev] using congrArg (·⁻¹) hde
          rw [mul_inv_rev, mul_inv_rev, inv_inv] at h1
          calc y * (x⁻¹ * y) = y * (y * x⁻¹) := by rw [hxinv_y]
            _ = y * y * x⁻¹ := by group
            _ = 1 := h1
        · left; apply h_abac; simpa only [zpow_one] using hde
        · apply h_w8_12
          calc x * x * y * (x⁻¹ * y) = x * x * y * (y * x⁻¹) := by rw [hxinv_y]
            _ = x * (x * (y * y) * x⁻¹) := by group
            _ = x * ((y * y) * x * x⁻¹) := by rw [← (hxy.pow_right 2).eq]; group
            _ = x * (y * y) := by group
            _ = 1 := by simpa only [zpow_one, zpow_two] using hde
        · left; apply h_bcbc
          have h1 : (x * x * (y⁻¹ * y⁻¹))⁻¹ = 1 := by
            simpa only [zpow_two, zpow_neg, mul_inv_rev] using congrArg (·⁻¹) hde
          rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv] at h1
          calc (x⁻¹ * y) * (x⁻¹ * y) = x⁻¹ * (y * x⁻¹) * y := by group
            _ = x⁻¹ * (x⁻¹ * y) * y := by rw [← hxinv_y]
            _ = (x⁻¹ * x⁻¹) * (y * y) := by group
            _ = (y * y) * (x⁻¹ * x⁻¹) := by rw [(hxy.pow_left 2).inv_left.pow_right 2 |>.eq]
            _ = 1 := by simpa only [mul_assoc] using h1
        · left; apply h_abcb
          calc x * (y⁻¹ * x) = x * (x * y⁻¹) := by rw [← hxy_inv]
            _ = x * x * y⁻¹ := by group
            _ = 1 := by simpa only [zpow_two, zpow_neg_one] using hde
        · left; apply h_abab; simpa only [zpow_two, zpow_zero, mul_one] using hde
        · apply h_w8_21
          calc x * (y⁻¹ * x) * y * y = x * (x * y⁻¹) * y * y := by rw [← hxy_inv]
            _ = x * x * y := by group
            _ = 1 := by simpa only [zpow_two, zpow_one] using hde
        · apply h_w8_3m2
          calc x * x * y⁻¹ * (y⁻¹ * x) = x * x * y⁻¹ * (x * y⁻¹) := by rw [← hxy_inv]
            _ = x * x * (y⁻¹ * x) * y⁻¹ := by group
            _ = x * x * (x * y⁻¹) * y⁻¹ := by rw [← hxy_inv]
            _ = x * x * x * (y⁻¹ * y⁻¹) := by group
            _ = 1 := by simpa only [show (3 : ℤ) = 2 + 1 from rfl, zpow_add, zpow_two, zpow_one, zpow_neg, mul_inv_rev, mul_assoc] using hde
        · apply h_w8_3m1
          calc x * (y⁻¹ * x) * (y⁻¹ * x) * y = x * (x * y⁻¹) * (x * y⁻¹) * y := by rw [← hxy_inv]
            _ = x * x * (y⁻¹ * x) * (y⁻¹ * y) := by group
            _ = x * x * (x * y⁻¹) := by rw [← hxy_inv]; group
            _ = x * x * x * y⁻¹ := by group
            _ = 1 := by simpa only [show (3 : ℤ) = 2 + 1 from rfl, zpow_add, zpow_two, zpow_one, zpow_neg_one, mul_assoc] using hde
        · apply h_w8_30
          calc x * x * (y⁻¹ * x) * y = x * x * (x * y⁻¹) * y := by rw [← hxy_inv]
            _ = x * x * x := by group
            _ = 1 := by simpa only [show (3 : ℤ) = 2 + 1 from rfl, zpow_add, zpow_two, zpow_one, zpow_zero, mul_one, mul_assoc] using hde
      rcases hcase with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 |
                        h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
      · exact hnorm hpow (Or.inl h0)
      · exact hnorm hneg (Or.inl ⟨by omega, by omega⟩)
      · exact hnorm hpow (Or.inr (Or.inl h0))
      · exact hnorm hneg (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inl h0)))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inl h0))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))))))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))))))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))
      · exact hnorm hpow (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))))))))
      · exact hnorm hneg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))))))
    have hcases : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (hodd_c4 s 0 hsub)
    · simp only [d16_sub, one_mul, add_zero] at hsub
      have hs' : (⟨s.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
      rw [hs'] at hsub
      exact False.elim (d16_let_nb hab hac hbc s (inv3_eq_of_mul_eq_one (hsq _ (d16_let_mem a b c s)) hsub))
    · exact Or.inl (hodd_c4 s 1 hsub)
    · left
      simp only [d16_sub, one_mul, add_zero] at hsub
      let i0 : Fin 16 := ⟨s.val % 16, Nat.mod_lt _ (by omega)⟩
      let i1 : Fin 16 := ⟨(s.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin 16 := ⟨(s.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
      let i3 : Fin 16 := ⟨(s.val + 3) % 16, Nat.mod_lt _ (by omega)⟩
      have h01 : d16_let a b c i0 ≠ d16_let a b c i1 := by
        have := d16_let_nb hab hac hbc i0
        have heq1 : (⟨(i0.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i1 := by ext; simp [i0, i1, Nat.add_mod]
        rw [heq1] at this; exact this
      have h12 : d16_let a b c i1 ≠ d16_let a b c i2 := by
        have := d16_let_nb hab hac hbc i1
        have heq2 : (⟨(i1.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i2 := by ext; simp [i1, i2, Nat.add_mod]
        rw [heq2] at this; exact this
      have h23 : d16_let a b c i2 ≠ d16_let a b c i3 := by
        have := d16_let_nb hab hac hbc i2
        have heq3 : (⟨(i2.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i3 := by ext; simp [i2, i3, Nat.add_mod]
        rw [heq3] at this; exact this
      by_cases h30 : d16_let a b c i3 = d16_let a b c i0
      · have h12_eq : d16_let a b c i1 * d16_let a b c i2 = 1 := by
          have h1 := congrArg (fun t => d16_let a b c i3 * t * d16_let a b c i3) hsub
          rw [← h30] at h1; simpa only [mul_assoc, hsq _ (d16_let_mem a b c i3), sq_mul (hsq _ (d16_let_mem a b c i3)), one_mul, mul_one] using h1
        exact False.elim (h12 (inv3_eq_of_mul_eq_one (hsq _ (d16_let_mem a b c i1)) h12_eq))
      · exact inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
          (d16_let_mem a b c i0) (d16_let_mem a b c i1) (d16_let_mem a b c i2) (d16_let_mem a b c i3)
          h01 h12 h23 h30 hsub
    · exact Or.inl (hodd_c4 s 2 hsub)
    · -- L = 6: every cyclic 6-subword of D16 evaluates to x^dx * y^dy = 1 in our 11 targets!
      have hpair_eval : ∀ (d1 e1 d2 e2 d3 e3 : ℤ),
          (x ^ d1 * y ^ e1) * (x ^ d2 * y ^ e2) * (x ^ d3 * y ^ e3) =
          x ^ (d1 + d2 + d3) * y ^ (e1 + e2 + e3) := fun d1 e1 d2 e2 d3 e3 => by
        calc (x ^ d1 * y ^ e1) * (x ^ d2 * y ^ e2) * (x ^ d3 * y ^ e3)
            = x ^ d1 * (y ^ e1 * x ^ d2) * y ^ e2 * (x ^ d3 * y ^ e3) := by group
          _ = x ^ d1 * (x ^ d2 * y ^ e1) * y ^ e2 * (x ^ d3 * y ^ e3) := by rw [← hcomm_xy d2 e1]
          _ = (x ^ d1 * x ^ d2) * ((y ^ e1 * y ^ e2) * x ^ d3) * y ^ e3 := by group
          _ = x ^ (d1 + d2) * (y ^ (e1 + e2) * x ^ d3) * y ^ e3 := by rw [zpow_add, zpow_add]
          _ = x ^ (d1 + d2) * (x ^ d3 * y ^ (e1 + e2)) * y ^ e3 := by rw [← hcomm_xy d3 (e1 + e2)]
          _ = (x ^ (d1 + d2) * x ^ d3) * (y ^ (e1 + e2) * y ^ e3) := by group
          _ = x ^ (d1 + d2 + d3) * y ^ (e1 + e2 + e3) := by rw [zpow_add, zpow_add]
      have hp_ab : a * b = x ^ (1 : ℤ) * y ^ (0 : ℤ) := by simp [x]
      have hp_ba : b * a = x ^ (-1 : ℤ) * y ^ (0 : ℤ) := by simp [hba]
      have hp_ac : a * c = x ^ (0 : ℤ) * y ^ (1 : ℤ) := by simp [y]
      have hp_ca : c * a = x ^ (0 : ℤ) * y ^ (-1 : ℤ) := by simp [hca]
      have hp_bc : b * c = x ^ (-1 : ℤ) * y ^ (1 : ℤ) := by simp [hbc_xy]
      have hp_cb : c * b = x ^ (1 : ℤ) * y ^ (-1 : ℤ) := by simp [hcb_xy, hxy_inv]
      have hres6 : HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
          HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
        fin_cases s <;> simp only [d16_sub, d16_let, one_mul] at hsub
        · apply h_of_zpow 3 0 (by rw [show a * b * a * b * a * b = (a * b) * (a * b) * (a * b) by group, hp_ab, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow (-3) 1 (by rw [show b * a * b * a * b * c = (b * a) * (b * a) * (b * c) by group, hp_ba, hp_bc, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 2 (-1) (by rw [show a * b * a * b * c * a = (a * b) * (a * b) * (c * a) by group, hp_ab, hp_ca, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow (-2) 2 (by rw [show b * a * b * c * a * c = (b * a) * (b * c) * (a * c) by group, hp_ba, hp_bc, hp_ac, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 1 (-2) (by rw [show a * b * c * a * c * a = (a * b) * (c * a) * (c * a) by group, hp_ab, hp_ca, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 0 2 (by rw [show b * c * a * c * a * b = (b * c) * (a * c) * (a * b) by group, hp_bc, hp_ac, hp_ab, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow (-1) (-2) (by rw [show c * a * c * a * b * a = (c * a) * (c * a) * (b * a) by group, hp_ca, hp_ba, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 2 1 (by rw [show a * c * a * b * a * b = (a * c) * (a * b) * (a * b) by group, hp_ac, hp_ab, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow (-2) 0 (by rw [show c * a * b * a * b * c = (c * a) * (b * a) * (b * c) by group, hp_ca, hp_ba, hp_bc, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 3 (-1) (by rw [show a * b * a * b * c * b = (a * b) * (a * b) * (c * b) by group, hp_ab, hp_cb, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow (-3) 2 (by rw [show b * a * b * c * b * c = (b * a) * (b * c) * (b * c) by group, hp_ba, hp_bc, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 2 (-2) (by rw [show a * b * c * b * c * a = (a * b) * (c * b) * (c * a) by group, hp_ab, hp_cb, hp_ca, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow (-1) 2 (by rw [show b * c * b * c * a * b = (b * c) * (b * c) * (a * b) by group, hp_bc, hp_ab, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 0 (-2) (by rw [show c * b * c * a * b * a = (c * b) * (c * a) * (b * a) by group, hp_cb, hp_ca, hp_ba, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow 1 1 (by rw [show b * c * a * b * a * b = (b * c) * (a * b) * (a * b) by group, hp_bc, hp_ab, hpair_eval] at hsub; exact hsub); omega
        · apply h_of_zpow (-2) (-1) (by rw [show c * a * b * a * b * a = (c * a) * (b * a) * (b * a) by group, hp_ca, hp_ba, hpair_eval] at hsub; exact hsub); omega
      rcases hres6 with h4 | h8
      · exact Or.inl h4
      · exact Or.inr (Or.inl h8)
    · exact Or.inl (hodd_c4 s 3 hsub)
    · -- L = 8: every cyclic 8-subword of D16 also evaluates to x^dx * y^dy = 1 in our 11 targets!
      have hpair_eval4 : ∀ (d1 e1 d2 e2 d3 e3 d4 e4 : ℤ),
          (x ^ d1 * y ^ e1) * (x ^ d2 * y ^ e2) * (x ^ d3 * y ^ e3) * (x ^ d4 * y ^ e4) =
          x ^ (d1 + d2 + d3 + d4) * y ^ (e1 + e2 + e3 + e4) := fun d1 e1 d2 e2 d3 e3 d4 e4 => by
        have hstep : ∀ (a1 b1 a2 b2 : ℤ),
            (x ^ a1 * y ^ b1) * (x ^ a2 * y ^ b2) = x ^ (a1 + a2) * y ^ (b1 + b2) := fun a1 b1 a2 b2 => by
          calc (x ^ a1 * y ^ b1) * (x ^ a2 * y ^ b2)
              = x ^ a1 * (y ^ b1 * x ^ a2) * y ^ b2 := by group
            _ = x ^ a1 * (x ^ a2 * y ^ b1) * y ^ b2 := by rw [← hcomm_xy a2 b1]
            _ = (x ^ a1 * x ^ a2) * (y ^ b1 * y ^ b2) := by group
            _ = x ^ (a1 + a2) * y ^ (b1 + b2) := by rw [zpow_add, zpow_add]
        rw [hstep, hstep, hstep]
      have hp_ab : a * b = x ^ (1 : ℤ) * y ^ (0 : ℤ) := by simp [x]
      have hp_ba : b * a = x ^ (-1 : ℤ) * y ^ (0 : ℤ) := by simp [hba]
      have hp_ac : a * c = x ^ (0 : ℤ) * y ^ (1 : ℤ) := by simp [y]
      have hp_ca : c * a = x ^ (0 : ℤ) * y ^ (-1 : ℤ) := by simp [hca]
      have hp_bc : b * c = x ^ (-1 : ℤ) * y ^ (1 : ℤ) := by simp [hbc_xy]
      have hp_cb : c * b = x ^ (1 : ℤ) * y ^ (-1 : ℤ) := by simp [hcb_xy, hxy_inv]
      have hres8 : HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
          HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
        fin_cases s <;> simp only [d16_sub, d16_let, one_mul] at hsub
        · apply h_of_zpow 3 (-1) (by rw [show a * b * a * b * a * b * c * a = (a * b) * (a * b) * (a * b) * (c * a) by group, hp_ab, hp_ca, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow (-3) 2 (by rw [show b * a * b * a * b * c * a * c = (b * a) * (b * a) * (b * c) * (a * c) by group, hp_ba, hp_bc, hp_ac, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 2 (-2) (by rw [show a * b * a * b * c * a * c * a = (a * b) * (a * b) * (c * a) * (c * a) by group, hp_ab, hp_ca, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow (-1) 2 (by rw [show b * a * b * c * a * c * a * b = (b * a) * (b * c) * (a * c) * (a * b) by group, hp_ba, hp_bc, hp_ac, hp_ab, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 0 (-2) (by rw [show a * b * c * a * c * a * b * a = (a * b) * (c * a) * (c * a) * (b * a) by group, hp_ab, hp_ca, hp_ba, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 1 2 (by rw [show b * c * a * c * a * b * a * b = (b * c) * (a * c) * (a * b) * (a * b) by group, hp_bc, hp_ac, hp_ab, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow (-2) (-1) (by rw [show c * a * c * a * b * a * b * c = (c * a) * (c * a) * (b * a) * (b * c) by group, hp_ca, hp_ba, hp_bc, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 3 0 (by rw [show a * c * a * b * a * b * c * b = (a * c) * (a * b) * (a * b) * (c * b) by group, hp_ac, hp_ab, hp_cb, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow (-3) 1 (by rw [show c * a * b * a * b * c * b * c = (c * a) * (b * a) * (b * c) * (b * c) by group, hp_ca, hp_ba, hp_bc, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 3 (-2) (by rw [show a * b * a * b * c * b * c * a = (a * b) * (a * b) * (c * b) * (c * a) by group, hp_ab, hp_cb, hp_ca, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow (-2) 2 (by rw [show b * a * b * c * b * c * a * b = (b * a) * (b * c) * (b * c) * (a * b) by group, hp_ba, hp_bc, hp_ab, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 1 (-2) (by rw [show a * b * c * b * c * a * b * a = (a * b) * (c * b) * (c * a) * (b * a) by group, hp_ab, hp_cb, hp_ca, hp_ba, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 0 2 (by rw [show b * c * b * c * a * b * a * b = (b * c) * (b * c) * (a * b) * (a * b) by group, hp_bc, hp_ab, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow (-1) (-2) (by rw [show c * b * c * a * b * a * b * a = (c * b) * (c * a) * (b * a) * (b * a) by group, hp_cb, hp_ca, hp_ba, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow 2 1 (by rw [show b * c * a * b * a * b * a * b = (b * c) * (a * b) * (a * b) * (a * b) by group, hp_bc, hp_ab, hpair_eval4] at hsub; exact hsub); omega
        · apply h_of_zpow (-3) 0 (by rw [show c * a * b * a * b * a * b * c = (c * a) * (b * a) * (b * a) * (b * c) by group, hp_ca, hp_ba, hp_bc, hpair_eval4] at hsub; exact hsub); omega
      rcases hres8 with h4 | h8
      · exact Or.inl h4
      · exact Or.inr (Or.inl h8)

private lemma inv3_comm_c_ab_of_abcbac {G : Type*} [Group G] {a b c : G}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * c * b * a * c = 1) : a * b * c = c * a * b := by
  simpa only [mul_assoc, ha2, hb2, hc2, sq_mul ha2, sq_mul hb2, sq_mul hc2, one_mul, mul_one] using
    congrArg (· * (c * a * b)) h

private lemma inv3_c4_of_abababc {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * a * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
  have hc_eq : c = a * b * a * b * a * b := by
    simpa only [mul_assoc, hc2, sq_mul hc2, mul_one, one_mul] using (congrArg (· * c) h).symm
  have hacac : a * c * a * c = 1 := by
    rw [hc_eq]; simp only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, one_mul]
  exact inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
    hac hac.symm hac hac.symm hacac

private lemma inv3_c4_or_c8_of_ababcac {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * c * a * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have h1 : a * b * a * b = c * a * c := by
    simpa only [mul_assoc, ha2, hc2, sq_mul ha2, sq_mul hc2, mul_one, one_mul] using congrArg (· * (c * a * c)) h
  have hord : a * b * a * b * a * b * a * b = 1 := by
    calc a * b * a * b * a * b * a * b = (a * b * a * b) * (a * b * a * b) := by group
      _ = (c * a * c) * (c * a * c) := by rw [h1]
      _ = 1 := by simp only [mul_assoc, ha2, hc2, sq_mul ha2, sq_mul hc2, one_mul]
  exact inv3_cayley_c4_or_c8_of_order4 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hab hord

private lemma inv3_c4_or_c8_of_ababcbc {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * c * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have h1 : a * b * a * b = c * b * c := by
    simpa only [mul_assoc, hb2, hc2, sq_mul hb2, sq_mul hc2, mul_one, one_mul] using congrArg (· * (c * b * c)) h
  have hord : a * b * a * b * a * b * a * b = 1 := by
    calc a * b * a * b * a * b * a * b = (a * b * a * b) * (a * b * a * b) := by group
      _ = (c * b * c) * (c * b * c) := by rw [h1]
      _ = 1 := by simp only [mul_assoc, hb2, hc2, sq_mul hb2, sq_mul hc2, one_mul]
  exact inv3_cayley_c4_or_c8_of_order4 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hab hord

private lemma inv3_c4_of_abacabc {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * c * a * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 := by
  have h1 : a * b * a = c * b * a * c := by
    simpa only [mul_assoc, ha2, hb2, hc2, sq_mul ha2, sq_mul hb2, sq_mul hc2, mul_one, one_mul] using
      congrArg (· * (c * b * a * c)) h
  have hbaba : b * a * b * a = 1 := by
    have hsq : (c * b * a * c) * (c * b * a * c) = 1 := by
      rw [← h1]; simp only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, one_mul]
    have h2 : c * (b * a * b * a) * c = 1 := by
      simpa only [mul_assoc, hc2, sq_mul hc2, one_mul] using hsq
    simpa only [mul_assoc, hc2, sq_mul hc2, one_mul, mul_one] using congrArg (fun x => c * x * c) h2
  have habab : a * b * a * b = 1 := by
    simpa only [mul_assoc, hb2, sq_mul hb2, one_mul, mul_one] using congrArg (fun x => b * x * b) hbaba
  exact inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 habab

theorem inv3_c4_or_c8_of_abcabcb {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * c * a * b * c * b = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have hb_comm : b = (a * b) * (c * a) * (a * b)⁻¹ * (c * a)⁻¹ := by
    have hb_eq : b = a * b * c * a * b * c := by
      simpa only [mul_assoc, hb2, sq_mul hb2, mul_one, one_mul] using (congrArg (· * b) h).symm
    rw [hb_eq]
    simp only [mul_inv_rev, ha_inv, hb_inv, hc_inv, mul_assoc, ha2, sq_mul ha2, one_mul]
  have haba_comm : a * b * a = (b * a) * (a * c) * (b * a)⁻¹ * (a * c)⁻¹ := by
    have h1 : a * b * a = a * ((a * b) * (c * a) * (a * b)⁻¹ * (c * a)⁻¹) * a := by rw [← hb_comm]
    rw [h1]
    simp only [mul_inv_rev, ha_inv, hb_inv, hc_inv, mul_assoc, ha2, sq_mul ha2, one_mul]
  have hcomm := hmeta (a * b) (c * a) (b * a) (a * c)
  rw [← hb_comm, ← haba_comm] at hcomm
  have hord : a * b * a * b * a * b * a * b = 1 := by
    simpa only [mul_assoc, ha2, hb2, sq_mul ha2, sq_mul hb2, one_mul, mul_one] using
      congrArg (· * (a * b * a * b)) hcomm
  exact inv3_cayley_c4_or_c8_of_order4 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hab hord

private lemma inv3_c4_or_c8_of_ababcabc {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * c * a * b * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b a b c a b c)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · simpa only [vec8] using h

private lemma inv3_c4_or_c8_of_ababcbac {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h : a * b * a * b * c * b * a * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b a b c b a c)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · simpa only [vec8] using h

theorem inv3_triple_commute_forces_c4_or_c8 {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (h1 : a * b * c = c * a * b) (h2 : b * c * a = a * b * c) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have hz1 : (a * b * c) * (a * b * c) = a * b * a * b := by
    calc (a * b * c) * (a * b * c) = (a * b) * (c * a * b) * c := by group
      _ = (a * b) * (a * b * c) * c := by rw [← h1]
      _ = a * b * a * b := by simp only [mul_assoc, hc2, sq_mul hc2, mul_one]
  have hz2 : (a * b * c) * (a * b * c) = b * c * b * c := by
    calc (a * b * c) * (a * b * c) = (b * c * a) * (b * c * a) := by rw [← h2]
      _ = (b * c) * (a * b * c) * a := by group
      _ = (b * c) * (b * c * a) * a := by rw [← h2]
      _ = b * c * b * c := by simp only [mul_assoc, ha2, sq_mul ha2, mul_one]
  have hw8 : a * b * a * b * c * b * c * b = 1 := by
    simpa only [mul_assoc, hb2, hc2, sq_mul hb2, sq_mul hc2, one_mul, mul_one] using
      congrArg (· * (c * b * c * b)) (hz1.symm.trans hz2)
  apply inv3_cayley_c4_or_c8_of_word8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (vec8 a b a b c b c b)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · intro i; fin_cases i <;> simp only [vec8]
    all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · simpa only [vec8] using hw8

/-- The 16 letters of `W_c = ababcabcbabacbac`. -/
def w16_let {G : Type*} (a b c : G) (i : Fin 16) : G :=
  match i.val with
  | 0 => a | 1 => b | 2 => a | 3 => b
  | 4 => c | 5 => a | 6 => b | 7 => c
  | 8 => b | 9 => a | 10 => b | 11 => a
  | 12 => c | 13 => b | 14 => a | _ => c

/-- Cyclic subword product of length `L` starting at index `s` in `W_c`. -/
def w16_sub {G : Type*} [Group G] (a b c : G) (s : Fin 16) : ℕ → G
  | 0 => 1
  | n + 1 => w16_sub a b c s n * w16_let a b c ⟨(s.val + n) % 16, Nat.mod_lt _ (by omega)⟩

/-- Prefix vertices `P16 i = w16_sub 0 i` of `W_c`. -/
def P16 {G : Type*} [Group G] (a b c : G) (i : Fin 16) : G :=
  w16_sub a b c ⟨0, by omega⟩ i.val

private lemma w16_sub_add {G : Type*} [Group G] (a b c : G) (s : Fin 16) (m n : ℕ) :
    w16_sub a b c s (m + n) =
      w16_sub a b c s m * w16_sub a b c ⟨(s.val + m) % 16, Nat.mod_lt _ (by omega)⟩ n := by
  induction n with
  | zero => simp [w16_sub]
  | succ n ih =>
    rw [← Nat.add_assoc, w16_sub, ih, w16_sub, mul_assoc]
    congr 2; ext; simp [Nat.add_assoc, Nat.add_mod]

private lemma w16_let_mem {G : Type*} (a b c : G) (i : Fin 16) :
    w16_let a b c i = a ∨ w16_let a b c i = b ∨ w16_let a b c i = c := by
  fin_cases i <;> simp only [w16_let]
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private lemma w16_let_nb {G : Type*} {a b c : G} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i : Fin 16) :
    w16_let a b c i ≠ w16_let a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases i <;> simp only [w16_let]
  all_goals first | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm

private lemma conj_one {G : Type*} [Group G] {x p : G} (h : x = 1) : p⁻¹ * x * p = 1 := by
  rw [h, mul_one, inv_mul_cancel]

private lemma conj_inv_one {G : Type*} [Group G] {x p : G} (h : x = 1) : p⁻¹ * x⁻¹ * p = 1 := by
  rw [h, inv_one, mul_one, inv_mul_cancel]

private lemma w16_sub_len5 {G : Type*} [Group G]
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (s : Fin 16) (hsub : w16_sub a b c s 5 = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have ha_i : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_i : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_i : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have ha2' := sq_mul ha2; have hb2' := sq_mul hb2; have hc2' := sq_mul hc2
  fin_cases s
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_assoc, one_mul] using hsub)
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * a * b * c) hsub)
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * b * c) hsub)
  · exact inv3_c4_or_c8_of_abcbc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * c) hsub)
  · exact inv3_c4_or_c8_of_abcbc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c) hsub)
  · exact False.elim (hc_ne (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * b) hsub))
  · exact Or.inl (inv3_c4_of_abc_eq_one ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := b) hsub))
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := 1) hsub)
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := c) hsub)
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := b * c) hsub)
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := a * b * c) hsub)
  · exact Or.inl (inv3_c4_of_abcac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := c) hsub))
  · exact Or.inl (inv3_c4_of_abcac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := a * c) hsub))
  · exact False.elim (hc_ne (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * a) hsub))
  · exact Or.inl (inv3_c4_of_abc_eq_one ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * c) hsub))
  · exact inv3_c4_or_c8_of_ababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c) hsub)

private lemma w16_sub_len6 {G : Type*} [Group G]
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (s : Fin 16) (hsub : w16_sub a b c s 6 = 1) :
    (HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
     HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 ∨
     HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 16) ∨
    a * b * c = c * a * b := by
  have ha_i : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_i : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_i : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have ha2' := sq_mul ha2; have hb2' := sq_mul hb2; have hc2' := sq_mul hc2
  have lift48 : ∀ {P Q R : Prop}, P ∨ Q → P ∨ Q ∨ R := fun h => h.elim Or.inl (fun q => Or.inr (Or.inl q))
  fin_cases s
  · exact Or.inl (Or.inl (inv3_c4_of_abcb ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * b) hsub)))
  · exact False.elim (hbc (inv3_eq_of_mul_eq_one hb2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * a) hsub)))
  · exact Or.inl (inv3_c4_c8_or_c16_of_abcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_assoc, one_mul] using hsub))
  · exact False.elim (hab (inv3_eq_of_mul_eq_one ha2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * c) hsub)))
  · exact Or.inr (inv3_comm_c_ab_of_abcbac ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c) hsub))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcb ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * b * c * b) hsub)))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcb ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * c * b) hsub)))
  · exact Or.inl (Or.inl (inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c * b) hsub)))
  · exact Or.inl (Or.inl (inv3_c4_of_abac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b) hsub)))
  · exact False.elim (hac (inv3_eq_of_mul_eq_one ha2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * b) hsub)))
  · exact Or.inl (inv3_c4_c8_or_c16_of_abcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := c) hsub))
  · exact False.elim (hab (inv3_eq_of_mul_eq_one ha2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * c * b) hsub)))
  · exact Or.inr (inv3_comm_c_ab_of_abcbac ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c * b * a * c) hsub))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * a * c) hsub)))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * c) hsub)))
  · exact Or.inl (Or.inl (inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c) hsub)))

private lemma w16_sub_len7 {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (s : Fin 16) (hsub : w16_sub a b c s 7 = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 := by
  have ha_i : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_i : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_i : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have ha2' := sq_mul ha2; have hb2' := sq_mul hb2; have hc2' := sq_mul hc2
  fin_cases s
  · exact Or.inl (inv3_c4_of_abababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * b * a * b * c) hsub))
  · exact inv3_c4_or_c8_of_abcabcb hmeta ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b) hsub)
  · exact inv3_c4_or_c8_of_abcabcb hmeta ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_assoc, one_mul] using hsub)
  · exact inv3_c4_or_c8_of_abcabcb hmeta ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * c * a * b * c * b) hsub)
  · exact inv3_c4_or_c8_of_abcabcb hmeta ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c * a * b * c * b) hsub)
  · exact Or.inl (inv3_c4_of_abc_eq_one ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := a * b) hsub))
  · exact inv3_c4_or_c8_of_ababcbc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := c) hsub)
  · exact inv3_c4_or_c8_of_ababcbc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := b * c) hsub)
  · exact Or.inl (inv3_c4_of_abababc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := a * b * c) hsub))
  · exact Or.inl (inv3_c4_of_abacabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := c * a * b * c) hsub))
  · exact Or.inl (inv3_c4_of_abacabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := a * c * a * b * c) hsub))
  · exact Or.inl (inv3_c4_of_abacabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := b * a * c * a * b * c) hsub))
  · exact Or.inl (inv3_c4_of_abacabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := 1) hsub))
  · exact Or.inl (inv3_c4_of_abc_eq_one ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * a * c) hsub))
  · exact inv3_c4_or_c8_of_ababcac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * c) hsub)
  · exact inv3_c4_or_c8_of_ababcac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c) hsub)

private lemma w16_sub_len8 {G : Type*} [Group G]
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (s : Fin 16) (hsub : w16_sub a b c s 8 = 1) :
    (HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
     HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 ∨
     HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 16) ∨
    a * b * c = c * a * b := by
  have ha_i : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hb_i : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc_i : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have ha2' := sq_mul ha2; have hb2' := sq_mul hb2; have hc2' := sq_mul hc2
  have lift48 : ∀ {P Q R : Prop}, P ∨ Q → P ∨ Q ∨ R := fun h => h.elim Or.inl (fun q => Or.inr (Or.inl q))
  fin_cases s
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_assoc, one_mul] using hsub)))
  · exact Or.inl (inv3_c4_c8_or_c16_of_abcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b) hsub))
  · exact False.elim (hab (inv3_eq_of_mul_eq_one ha2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * b * c) hsub)))
  · exact Or.inr (inv3_comm_c_ab_of_abcbac ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * c) hsub))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcbac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := 1) hsub)))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcbac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := c) hsub)))
  · exact Or.inl (Or.inl (inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * c * b) hsub)))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := a * b * c) hsub)))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := c * a * b * c) hsub)))
  · exact Or.inl (inv3_c4_c8_or_c16_of_abcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_inv_one (p := a * c) hsub))
  · exact False.elim (hab (inv3_eq_of_mul_eq_one ha2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * a * c * b) hsub)))
  · exact Or.inr (inv3_comm_c_ab_of_abcbac ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * c * b * a * c) hsub))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcbac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c * b * a * c) hsub)))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcbac ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := b * a * c) hsub)))
  · exact Or.inl (Or.inl (inv3_c4_of_abab ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := a * c) hsub)))
  · exact Or.inl (lift48 (inv3_c4_or_c8_of_ababcabc ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 (by simpa only [w16_sub, w16_let, mul_inv_rev, ha_i, hb_i, hc_i, mul_assoc, ha2, hb2, hc2, ha2', hb2', hc2', mul_one, one_mul] using conj_one (p := c) hsub)))

/-- Every 3-involution metabelian Cayley graph either has `C_4`, `C_8`, or `C_16`,
    or satisfies `a * b * c = c * a * b`. -/
theorem metabelian_w16_cycle_or_commute {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) :
    (HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
     HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 ∨
     HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 16) ∨
    a * b * c = c * a * b := by
  have hW : w16_sub a b c ⟨0, by omega⟩ 16 = 1 := by
    simpa only [w16_sub, w16_let, mul_assoc, one_mul] using metabelian_w16_eq_one hmeta ha2 hb2 hc2
  by_cases hinj : Function.Injective (P16 a b c)
  · left; right; right
    refine ⟨by omega, P16 a b c, hinj, ?_⟩
    intro i
    have hstep : (P16 a b c i)⁻¹ * P16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ =
        w16_let a b c i := by
      by_cases hi : i.val < 15
      · have hmod : (i.val + 1) % 16 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [P16, hmod, w16_sub, zero_add]
        have : (⟨i.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        rw [this]; group
      · have hi15 : i = ⟨15, by omega⟩ := Fin.ext (by omega)
        subst hi15; simp only [P16]
        have h16 : w16_sub a b c ⟨0, by omega⟩ 15 * w16_let a b c ⟨15, by omega⟩ = 1 := hW
        rw [eq_inv_of_mul_eq_one_left h16, inv_inv]; simp only [w16_sub, mul_one]
    change (P16 a b c i)⁻¹ * P16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ = a ∨
           (P16 a b c i)⁻¹ * P16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ = b ∨
           (P16 a b c i)⁻¹ * P16 a b c ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ = c
    rw [hstep]; exact w16_let_mem a b c i
  · have ⟨i, j, hij, hne_ij⟩ : ∃ i j : Fin 16, P16 a b c i = P16 a b c j ∧ i ≠ j := by
      apply Classical.byContradiction; intro h
      exact hinj (fun i j hij => Classical.byContradiction fun hne => h ⟨i, j, hij, hne⟩)
    have ⟨p, q, hpq, heq⟩ : ∃ p q : Fin 16, p.val < q.val ∧ P16 a b c p = P16 a b c q := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    have ⟨s, L, hL1, hL8, hsub⟩ : ∃ s : Fin 16, ∃ L : ℕ, 1 ≤ L ∧ L ≤ 8 ∧ w16_sub a b c s L = 1 := by
      by_cases hle : q.val - p.val ≤ 8
      · refine ⟨p, q.val - p.val, by omega, hle, ?_⟩
        have hsplit : q.val = p.val + (q.val - p.val) := by omega
        have h1 : P16 a b c q = P16 a b c p * w16_sub a b c p (q.val - p.val) := by
          simp only [P16]; conv_lhs => rw [hsplit]
          rw [w16_sub_add]; congr 2; ext; simp [Nat.mod_eq_of_lt p.isLt]
        rw [← heq] at h1
        simpa only [inv_mul_cancel, inv_mul_cancel_left] using (congrArg ((P16 a b c p)⁻¹ * ·) h1).symm
      · refine ⟨q, 16 - (q.val - p.val), by omega, by omega, ?_⟩
        have hsplit1 : 16 = q.val + (16 - q.val) := by omega
        have h1 : P16 a b c q * w16_sub a b c q (16 - q.val) = 1 := by
          simp only [P16]
          have h2 := w16_sub_add a b c ⟨0, by omega⟩ q.val (16 - q.val)
          rw [← hsplit1, hW] at h2
          have hqmod : (⟨(0 + q.val) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = q :=
            Fin.ext (by simp [Nat.mod_eq_of_lt q.isLt])
          rw [hqmod] at h2; exact h2.symm
        rw [← heq] at h1
        have h2 : w16_sub a b c q (16 - q.val) * P16 a b c p = 1 := by
          simpa only [mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] using
            congrArg (fun x => (P16 a b c p)⁻¹ * x * P16 a b c p) h1
        have hsplit2 : 16 - (q.val - p.val) = (16 - q.val) + p.val := by omega
        rw [hsplit2, w16_sub_add]
        have hmod : (⟨(q.val + (16 - q.val)) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = ⟨0, by omega⟩ :=
          Fin.ext (by omega)
        rw [hmod]; exact h2
    have hne : ∀ x, (x = a ∨ x = b ∨ x = c) → x ≠ 1 := by rintro x (rfl | rfl | rfl) <;> assumption
    have hsq : ∀ x, (x = a ∨ x = b ∨ x = c) → x * x = 1 := by rintro x (rfl | rfl | rfl) <;> assumption
    have lift48 : ∀ {P Q R : Prop}, P ∨ Q → P ∨ Q ∨ R := fun h => h.elim Or.inl (fun q => Or.inr (Or.inl q))
    have hcases : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [w16_sub, one_mul, add_zero] at hsub
      have hs' : (⟨s.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
      rw [hs'] at hsub; exact False.elim (hne _ (w16_let_mem a b c s) hsub)
    · simp only [w16_sub, one_mul, add_zero] at hsub
      have hs' : (⟨s.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
      rw [hs'] at hsub
      exact False.elim (w16_let_nb hab hac hbc s (inv3_eq_of_mul_eq_one (hsq _ (w16_let_mem a b c s)) hsub))
    · simp only [w16_sub, one_mul, add_zero] at hsub
      let i0 : Fin 16 := ⟨s.val % 16, Nat.mod_lt _ (by omega)⟩
      let i1 : Fin 16 := ⟨(s.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin 16 := ⟨(s.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
      have h01 : w16_let a b c i0 ≠ w16_let a b c i1 := by
        have := w16_let_nb hab hac hbc i0
        have heq1 : (⟨(i0.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i1 := by ext; simp [i0, i1, Nat.add_mod]
        rw [heq1] at this; exact this
      left; left
      by_cases h02 : w16_let a b c i0 = w16_let a b c i2
      · have hy1 : w16_let a b c i1 = 1 := by
          have h1 := congrArg (fun t => w16_let a b c i0 * t * w16_let a b c i0) hsub
          rw [← h02] at h1
          simpa only [mul_assoc, hsq _ (w16_let_mem a b c i0), sq_mul (hsq _ (w16_let_mem a b c i0)), one_mul, mul_one] using h1
        exact False.elim (hne _ (w16_let_mem a b c i1) hy1)
      · have hxy_eq_z : w16_let a b c i0 * w16_let a b c i1 = w16_let a b c i2 := by
          simpa only [mul_assoc, hsq _ (w16_let_mem a b c i2), sq_mul (hsq _ (w16_let_mem a b c i2)), mul_one, one_mul] using
            congrArg (· * w16_let a b c i2) hsub
        have hxyxy : w16_let a b c i0 * w16_let a b c i1 * w16_let a b c i0 * w16_let a b c i1 = 1 := by
          calc w16_let a b c i0 * w16_let a b c i1 * w16_let a b c i0 * w16_let a b c i1
              = (w16_let a b c i0 * w16_let a b c i1) * (w16_let a b c i0 * w16_let a b c i1) := by group
            _ = w16_let a b c i2 * w16_let a b c i2 := by rw [hxy_eq_z]
            _ = 1 := hsq _ (w16_let_mem a b c i2)
        exact inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
          (w16_let_mem a b c i0) (w16_let_mem a b c i1) (w16_let_mem a b c i0) (w16_let_mem a b c i1)
          h01 h01.symm h01 h01.symm hxyxy
    · simp only [w16_sub, one_mul, add_zero] at hsub
      let i0 : Fin 16 := ⟨s.val % 16, Nat.mod_lt _ (by omega)⟩
      let i1 : Fin 16 := ⟨(s.val + 1) % 16, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin 16 := ⟨(s.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
      let i3 : Fin 16 := ⟨(s.val + 3) % 16, Nat.mod_lt _ (by omega)⟩
      have h01 : w16_let a b c i0 ≠ w16_let a b c i1 := by
        have := w16_let_nb hab hac hbc i0
        have heq1 : (⟨(i0.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i1 := by ext; simp [i0, i1, Nat.add_mod]
        rw [heq1] at this; exact this
      have h12 : w16_let a b c i1 ≠ w16_let a b c i2 := by
        have := w16_let_nb hab hac hbc i1
        have heq2 : (⟨(i1.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i2 := by ext; simp [i1, i2, Nat.add_mod]
        rw [heq2] at this; exact this
      have h23 : w16_let a b c i2 ≠ w16_let a b c i3 := by
        have := w16_let_nb hab hac hbc i2
        have heq3 : (⟨(i2.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = i3 := by ext; simp [i2, i3, Nat.add_mod]
        rw [heq3] at this; exact this
      left; left
      by_cases h30 : w16_let a b c i3 = w16_let a b c i0
      · have h12_eq : w16_let a b c i1 * w16_let a b c i2 = 1 := by
          have h1 := congrArg (fun t => w16_let a b c i3 * t * w16_let a b c i3) hsub
          rw [← h30] at h1
          simpa only [mul_assoc, hsq _ (w16_let_mem a b c i3), sq_mul (hsq _ (w16_let_mem a b c i3)), one_mul, mul_one] using h1
        exact False.elim (h12 (inv3_eq_of_mul_eq_one (hsq _ (w16_let_mem a b c i1)) h12_eq))
      · exact inv3_cayley_c4_of_word4 ha_ne hb_ne hc_ne ha2 hb2 hc2
          (w16_let_mem a b c i0) (w16_let_mem a b c i1) (w16_let_mem a b c i2) (w16_let_mem a b c i3)
          h01 h12 h23 h30 hsub
    · exact Or.inl (lift48 (w16_sub_len5 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 s hsub))
    · exact w16_sub_len6 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 s hsub
    · exact Or.inl (lift48 (w16_sub_len7 hmeta ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 s hsub))
    · exact w16_sub_len8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 s hsub

private lemma cayley3Inv_rot_eq {G : Type*} [Group G] {a b c : G}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) :
    cayley3Inv hb_ne hc_ne ha_ne hb2 hc2 ha2 = cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2 := by
  ext x y; simp only [cayley3Inv]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **FLAGSHIP UNCONDITIONAL THEOREM (ZERO GIRTH ASSUMPTION)**:
    Every 3-involution metabelian cubic Cayley graph (over ANY finite or infinite metabelian group)
    contains a simple cycle of length 4, 8, or 16. -/
theorem metabelian_3inv_has_c4_c8_or_c16 {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) :
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 4 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 8 ∨
    HasSimpleCycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) 16 := by
  rcases metabelian_w16_cycle_or_commute hmeta ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 with hcyc | h1
  · exact hcyc
  · rcases metabelian_w16_cycle_or_commute hmeta hb_ne hc_ne ha_ne hbc hab.symm hac.symm hb2 hc2 ha2 with hcyc2 | h2
    · rw [cayley3Inv_rot_eq ha_ne hb_ne hc_ne ha2 hb2 hc2] at hcyc2
      exact hcyc2
    · rcases inv3_triple_commute_forces_c4_or_c8 ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 h1 h2 with h4 | h8
      · exact Or.inl h4
      · exact Or.inr (Or.inl h8)

/-- **FLAGSHIP COROLLARY**: Every 3-involution metabelian cubic Cayley graph satisfies
    the Erdős–Gyárfás Conjecture unconditionally. -/
theorem metabelian_3inv_erdos_gyarfas {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b c : G} (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hc_ne : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) :
    HasPow2Cycle (cayley3Inv ha_ne hb_ne hc_ne ha2 hb2 hc2) := by
  rcases metabelian_3inv_has_c4_c8_or_c16 hmeta ha_ne hb_ne hc_ne hab hac hbc ha2 hb2 hc2 with h4 | h8 | h16
  · exact hasPow2Cycle_of_c4 h4
  · exact hasPow2Cycle_of_c8 h8
  · exact hasPow2Cycle_of_c16 h16

-- ============================================================================
-- Section 4: 1-Involution Metabelian Universal Involution Law & W32 Identity
-- ============================================================================

/-- In any metabelian group with `b^2 = 1`, `b` inverts `[a, b] = a * b * a⁻¹ * b`. -/
theorem metabelian_1inv_base_invert {G : Type*} [Group G] {a b : G} (hb2 : b * b = 1) :
    b * (a * b * a⁻¹ * b) * b = (a * b * a⁻¹ * b)⁻¹ := by
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  simp only [mul_inv_rev, inv_inv, hb_inv, mul_assoc, hb2, sq_mul hb2, mul_one, one_mul]

/-- If `g` is a commutator inverted by `b`, then `a * g * a⁻¹` is ALSO inverted by `b`. -/
theorem metabelian_1inv_conj_invert {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b x y : G} (hb2 : b * b = 1)
    (hg : b * (x * y * x⁻¹ * y⁻¹) * b = (x * y * x⁻¹ * y⁻¹)⁻¹) :
    b * (a * (x * y * x⁻¹ * y⁻¹) * a⁻¹) * b = (a * (x * y * x⁻¹ * y⁻¹) * a⁻¹)⁻¹ := by
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hcomm := hmeta a⁻¹ b (b * x * b) (b * y * b)
  have hbx : (b * x * b) * (b * y * b) * (b * x * b)⁻¹ * (b * y * b)⁻¹ =
      b * (x * y * x⁻¹ * y⁻¹) * b := by
    simp only [mul_inv_rev, hb_inv, mul_assoc, hb2, sq_mul hb2, one_mul]
  rw [hbx, hg] at hcomm
  have hba : b * a * b = a * (a⁻¹ * b * a * b⁻¹) := by rw [hb_inv]; group
  have hba_inv : b * a⁻¹ * b = (a⁻¹ * b * a * b⁻¹)⁻¹ * a⁻¹ := by rw [hb_inv]; group
  calc b * (a * (x * y * x⁻¹ * y⁻¹) * a⁻¹) * b
      = (b * a * b) * (b * (x * y * x⁻¹ * y⁻¹) * b) * (b * a⁻¹ * b) := by
        simp only [mul_assoc, hb2, sq_mul hb2, one_mul]
    _ = (a * (a⁻¹ * b * a * b⁻¹)) * (x * y * x⁻¹ * y⁻¹)⁻¹ * ((a⁻¹ * b * a * b⁻¹)⁻¹ * a⁻¹) := by
        rw [hba, hg, hba_inv]
    _ = a * ((a⁻¹ * b * a * b⁻¹) * (x * y * x⁻¹ * y⁻¹)⁻¹) * (a⁻¹ * b * a * b⁻¹)⁻¹ * a⁻¹ := by
        group
    _ = a * ((x * y * x⁻¹ * y⁻¹)⁻¹ * (a⁻¹ * b * a * b⁻¹)) * (a⁻¹ * b * a * b⁻¹)⁻¹ * a⁻¹ := by
        rw [hcomm]
    _ = (a * (x * y * x⁻¹ * y⁻¹) * a⁻¹)⁻¹ := by group

/-- Universal Involution Law: if `b * g * b = g⁻¹` and `b^2 = 1`, then `(b * g)^2 = 1`. -/
theorem metabelian_1inv_involution_law {G : Type*} [Group G] {b g : G}
    (hb2 : b * b = 1) (hg : b * g * b = g⁻¹) : (b * g) * (b * g) = 1 := by
  calc (b * g) * (b * g) = (b * g * b) * g := by group
    _ = g⁻¹ * g := by rw [hg]
    _ = 1 := inv_mul_cancel g

/-- Exact 14-letter universal identity in every metabelian 1-involution group. -/
theorem metabelian_1inv_w14_eq_one {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b : G} (hb2 : b * b = 1) :
    b * a * a * b * a⁻¹ * b * a⁻¹ * b * a * a * b * a⁻¹ * b * a⁻¹ = 1 := by
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hbase : b * (a * b * a⁻¹ * b⁻¹) * b = (a * b * a⁻¹ * b⁻¹)⁻¹ := by
    rw [hb_inv]; exact metabelian_1inv_base_invert hb2
  have hconj := metabelian_1inv_conj_invert hmeta hb2 hbase
  have hinv := metabelian_1inv_involution_law hb2 hconj
  simpa only [hb_inv, mul_assoc] using hinv

/-- Exact 32-letter lamplighter identity `W32_clean = b a^5 b a^-4 b a^2 b a^2 b a^-5 b a^3 b a^-2 b a^-1 = 1`
    in EVERY metabelian 1-involution group! -/
theorem metabelian_1inv_w32_eq_one {G : Type*} [Group G] (hmeta : IsMetabelian G)
    {a b : G} (hb2 : b * b = 1) :
    (b * a ^ 5 * b * a⁻¹ ^ 4 * b * a ^ 2 * b * a ^ 2) *
    (b * a⁻¹ ^ 5 * b * a ^ 3 * b * a⁻¹ ^ 2 * b * a⁻¹) = 1 := by
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hcomm := hmeta b (a ^ 5) (a * b * a⁻¹) (a ^ 2)
  have h1 : b * a ^ 5 * b⁻¹ * (a ^ 5)⁻¹ = b * a ^ 5 * b * a⁻¹ ^ 5 := by
    rw [hb_inv, inv_pow]
  have h2 : (a * b * a⁻¹) * a ^ 2 * (a * b * a⁻¹)⁻¹ * (a ^ 2)⁻¹ =
      a * b * a ^ 2 * b * a⁻¹ ^ 3 := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, hb_inv]
    group
  rw [h1, h2] at hcomm
  have h3 := congrArg (· * ((b * a ^ 5 * b * a⁻¹ ^ 5)⁻¹ * (a * b * a ^ 2 * b * a⁻¹ ^ 3)⁻¹)) hcomm
  have h4 : (b * a ^ 5 * b * a⁻¹ ^ 5) * (a * b * a ^ 2 * b * a⁻¹ ^ 3) *
      (b * a ^ 5 * b * a⁻¹ ^ 5)⁻¹ * (a * b * a ^ 2 * b * a⁻¹ ^ 3)⁻¹ = 1 := by
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h3
  have hinv1 : (b * a ^ 5 * b * a⁻¹ ^ 5)⁻¹ = a ^ 5 * b * a⁻¹ ^ 5 * b := by
    simp only [mul_inv_rev, inv_pow, inv_inv, hb_inv, mul_assoc]
  have hinv2 : (a * b * a ^ 2 * b * a⁻¹ ^ 3)⁻¹ = a ^ 3 * b * a⁻¹ ^ 2 * b * a⁻¹ := by
    simp only [mul_inv_rev, inv_pow, inv_inv, hb_inv, mul_assoc]
  rw [hinv1, hinv2] at h4
  have h5 : (b * a ^ 5 * b * a⁻¹ ^ 4 * b * a ^ 2 * b * a ^ 2) *
      (b * a⁻¹ ^ 5 * b * a ^ 3 * b * a⁻¹ ^ 2 * b * a⁻¹) =
      (b * a ^ 5 * b * a⁻¹ ^ 5) * (a * b * a ^ 2 * b * a⁻¹ ^ 3) *
      (a ^ 5 * b * a⁻¹ ^ 5 * b) * (a ^ 3 * b * a⁻¹ ^ 2 * b * a⁻¹) := by
    group
  rw [h5]
  exact h4

end E64Wave10Agent2
