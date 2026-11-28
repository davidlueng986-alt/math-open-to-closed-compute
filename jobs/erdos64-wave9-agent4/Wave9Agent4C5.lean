import Wave9Agent4Core

namespace E64Wave9Agent4
open Finset BigOperators

/-! ### Section 4: THEOREM 1 — Unconditional Closure of ALL Cubic `C_5`-Factor Graphs -/

/-- Theorem 10: A chord inside any `C_5` creates a `C_4`. -/
theorem c5_no_chord {ι : Type*} (G : FactorGraph ι 5) (c : ι) (p : Fin 5)
    (hchord : (G.M (c, p)).1 = c) : HasSimpleCycle G.toSimpleGraph 4 := by
  let q := (G.M (c, p)).2
  have hMq : G.M (c, p) = (c, q) := Prod.ext hchord rfl
  have hpq : p ≠ q := fun h => G.M_no_fix (c, p) (by rw [hMq, h])
  have hnot_adj := G.M_no_cycle_edge c p
  have hnot1 : q ≠ nextPort 5 (by omega) p := by
    rcases hnot_adj with ⟨h1, _⟩ | h2
    · intro heq; exact h1 (by rw [hMq, heq])
    · exact absurd hchord h2
  have hnot2 : p ≠ nextPort 5 (by omega) q := by
    rcases hnot_adj with ⟨_, h1⟩ | h2
    · intro heq; exact h1 (Prod.ext rfl heq)
    · exact absurd hchord h2
  have hcw := cwDist_pos_lt p q hpq
  have hcw23 : cwDist 5 p q = 2 ∨ cwDist 5 p q = 3 := by
    have hp := p.isLt; have hq := q.isLt
    have h1 : q.1 ≠ (p.1 + 1) % 5 := fun h => hnot1 (Fin.ext h)
    have h2 : p.1 ≠ (q.1 + 1) % 5 := fun h => hnot2 (Fin.ext h)
    simp only [cwDist] at hcw ⊢
    omega
  let dir : Bool := decide (cwDist 5 p q = 2)
  have hlen3 : (if dir then 5 - cwDist 5 p q else cwDist 5 p q) = 3 := by
    rcases hcw23 with h | h <;> simp [dir, h]
  refine ⟨by omega, fun j : Fin 4 => (c, arcVertex 5 (by omega) p dir j.1), ?_, ?_⟩
  · intro j1 j2 heq
    exact Fin.ext (arcVertex_inj 5 (by omega) p dir j1.1 j2.1 (by omega) (by omega) (congrArg Prod.snd heq))
  · intro j
    by_cases hj : j.1 < 3
    · have hmod : (j.1 + 1) % 4 = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      exact arcVertex_adj_step G c p dir j.1
    · have hj3 : j.1 = 3 := by omega
      have hmod : (j.1 + 1) % 4 = 0 := by omega
      show G.toSimpleGraph.Adj (c, arcVertex 5 (by omega) p dir j.1) (c, arcVertex 5 (by omega) p dir ((j.1 + 1) % 4))
      rw [hmod, hj3, arcVertex_zero]
      have hend : arcVertex 5 (by omega) p dir 3 = q := by
        rw [← hlen3]
        exact arcVertex_end 5 (by omega) p q hpq dir
      rw [hend]
      right
      rw [← hMq, G.M_invol]

/-- Theorem 11: Any parallel edge between two `C_5`'s unconditionally forces `C_4` or `C_8`. -/
theorem c5_no_parallel {ι : Type*} (G : FactorGraph ι 5) (c1 c2 : ι) (hne : c1 ≠ c2)
    (p1 q1 p2 q2 : Fin 5) (hpq1 : p1 ≠ q1) (hpq2 : p2 ≠ q2)
    (hm1 : G.M (c1, q1) = (c2, p2)) (hm2 : G.M (c2, q2) = (c1, p1)) :
    HasDyadicCycle G.toSimpleGraph := by
  let cyc : Fin 2 → ι := ![c1, c2]
  have hcyc : Function.Injective cyc := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [cyc]
  let pin : Fin 2 → Fin 5 := ![p1, p2]
  let qout : Fin 2 → Fin 5 := ![q1, q2]
  have hpq : ∀ t, pin t ≠ qout t := by intro t; fin_cases t <;> assumption
  have hmatch : ∀ t : Fin 2,
      G.M (cyc t, qout t) = (cyc ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩,
                             pin ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩) := by
    intro t; fin_cases t <;> simpa [cyc, pin, qout]
  have hd1 : minDist 5 p1 q1 = 1 ∨ minDist 5 p1 q1 = 2 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt p1 q1 hpq1
    simp only [minDist]; omega
  have hd2 : minDist 5 p2 q2 = 1 ∨ minDist 5 p2 q2 = 2 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt p2 q2 hpq2
    simp only [minDist]; omega
  rcases hd1 with d1 | d1 <;> rcases hd2 with d2 | d2
  · have h := lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch ∅
    refine ⟨2, le_rfl, ?_⟩
    convert h using 1; simp [Fin.sum_univ_two, pin, qout, d1, d2]
  · have h := lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch {0}
    refine ⟨3, by omega, ?_⟩
    convert h using 1; simp [Fin.sum_univ_two, pin, qout, d1, d2]
  · have h := lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch {1}
    refine ⟨3, by omega, ?_⟩
    convert h using 1; simp [Fin.sum_univ_two, pin, qout, d1, d2]
  · have h := lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch Finset.univ
    refine ⟨3, by omega, ?_⟩
    convert h using 1; simp [Fin.sum_univ_two, pin, qout, d1, d2]

/-- Theorem 12: Any simple 4-cycle in the quotient `H = G / F` of a `C_5`-factor
    unconditionally forces `C_8` or `C_16` in `G`. -/
theorem c5_no_quotient_c4 {ι : Type*} (G : FactorGraph ι 5)
    (cyc : Fin 4 → ι) (hcyc : Function.Injective cyc)
    (pin qout : Fin 4 → Fin 5) (hpq : ∀ t, pin t ≠ qout t)
    (hmatch : ∀ t : Fin 4,
      G.M (cyc t, qout t) = (cyc ⟨(t.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩,
                             pin ⟨(t.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩)) :
    HasDyadicCycle G.toSimpleGraph := by
  classical
  let d : Fin 4 → ℕ := fun t => minDist 5 (pin t) (qout t)
  have hd : ∀ t, d t = 1 ∨ d t = 2 := by
    intro t
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin t) (qout t) (hpq t)
    simp only [d, minDist]; omega
  let A := Finset.univ.filter (fun t : Fin 4 => d t = 1)
  let B := Finset.univ.filter (fun t : Fin 4 => d t = 2)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro t htA htB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at htA htB; omega
  have hAB_union : A ∪ B = Finset.univ := by
    ext t; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hd t
  have hcard : A.card + B.card = 4 := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]; simp
  have hlift_xy : ∀ x ≤ A.card, ∀ y ≤ B.card,
      HasSimpleCycle G.toSimpleGraph (2 * A.card + 3 * B.card + 3 * x + y) := by
    intro x hx y hy
    obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
    obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
    have h := lift_from_subset_choices G 4 (by omega) cyc hcyc pin qout hpq hmatch (Ax ∪ By)
    convert h using 1
    rw [← hAB_union, Finset.sum_union hAB_disj]
    have hsumA : ∑ t ∈ A, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) = 2 * A.card + 3 * x := by
      have h1 : ∑ t ∈ A, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) =
          ∑ t ∈ A, (2 + if t ∈ Ax then 3 else 0) := by
        apply Finset.sum_congr rfl; intro t ht
        have hdt : d t = 1 := (Finset.mem_filter.mp ht).2
        have hnotB : t ∉ By := fun h => Finset.disjoint_left.mp hAB_disj ht (hBy_sub h)
        by_cases htx : t ∈ Ax <;> simp [htx, hnotB, hdt]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAx_sub,
          Finset.sum_const, smul_eq_mul, hAx_card]; ring
    have hsumB : ∑ t ∈ B, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) = 3 * B.card + y := by
      have h1 : ∑ t ∈ B, (if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) =
          ∑ t ∈ B, (3 + if t ∈ By then 1 else 0) := by
        apply Finset.sum_congr rfl; intro t ht
        have hdt : d t = 2 := (Finset.mem_filter.mp ht).2
        have hnotA : t ∉ Ax := fun h => Finset.disjoint_left.mp hAB_disj (hAx_sub h) ht
        by_cases hty : t ∈ By <;> simp [hty, hnotA, hdt]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBy_sub,
          Finset.sum_const, smul_eq_mul, hBy_card]; ring
    change 2 * A.card + 3 * B.card + 3 * x + y =
      (∑ t ∈ A, if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1) +
      (∑ t ∈ B, if t ∈ Ax ∪ By then 5 - d t + 1 else d t + 1)
    rw [hsumA, hsumB]; ring
  have hAc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  rcases hAc with h | h | h | h | h
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 0 (by omega) 4 (by omega) using 1; omega
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 1 (by omega) 2 (by omega) using 1; omega
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 2 (by omega) 0 (by omega) using 1; omega
  · refine ⟨4, by omega, ?_⟩; convert hlift_xy 2 (by omega) 1 (by omega) using 1; omega
  · refine ⟨3, by omega, ?_⟩; convert hlift_xy 0 (by omega) 0 (by omega) using 1; omega

def schedC5 (t : ℕ) : ℕ :=
  if t % 4 = 3 then 2 else 1

/-- Theorem 13: `[1, 1, 1, 2]` lift spectrum on `C_5` hits a power of 2 for all `r ≥ 2, r ≠ 3, 5`. -/
theorem c5_schedule_1112_dyadic_all_r (a b c : ℕ)
    (hc : c = 1 ∨ c = 2)
    (hab_bal : 3 * b ≤ a + 3 ∧ a ≤ 3 * b + 3)
    (hr_ne3 : a + b + 1 ≠ 3) (hr_ne5 : a + b + 1 ≠ 5) (hr_ge2 : 1 ≤ a + b) :
    ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * a + 3 * b + (c + 1) + 3 * x + y + (5 - 2 * c) * z = 2 ^ e := by
  by_cases hb5 : 5 ≤ b
  · let Lmin := 2 * a + 3 * b + (c + 1)
    let Lmax := 5 * a + 4 * b + (6 - c)
    obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) (by omega)
    by_cases hle : 2 ^ e - Lmin ≤ 3 * a + b
    · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (2 ^ e - Lmin) (by omega) hle
      exact ⟨x, hx, y, hy, 0, by omega, e, he, by omega⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (2 ^ e - Lmin - (5 - 2 * c)) (by omega) (by omega)
      exact ⟨x, hx, y, hy, 1, le_rfl, e, he, by omega⟩
  · by_cases hb2 : 2 ≤ b
    · let Lmin := 2 * a + 3 * b + (c + 1)
      let Lmax := 5 * a + 4 * b + (6 - c)
      have hhit : (Lmin ≤ 16 ∧ 16 ≤ Lmax) ∨ (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by
        omega
      rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hle : 16 - Lmin ≤ 3 * a + b
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (16 - Lmin) hb2 hle
          exact ⟨x, hx, y, hy, 0, by omega, 4, by omega, by omega⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (16 - Lmin - (5 - 2 * c)) hb2 (by omega)
          exact ⟨x, hx, y, hy, 1, le_rfl, 4, by omega, by omega⟩
      · by_cases hle : 32 - Lmin ≤ 3 * a + b
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (32 - Lmin) hb2 hle
          exact ⟨x, hx, y, hy, 0, by omega, 5, by omega, by omega⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (32 - Lmin - (5 - 2 * c)) hb2 (by omega)
          exact ⟨x, hx, y, hy, 1, le_rfl, 5, by omega, by omega⟩
      · by_cases hle : 64 - Lmin ≤ 3 * a + b
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (64 - Lmin) hb2 hle
          exact ⟨x, hx, y, hy, 0, by omega, 6, by omega, by omega⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := frob_3_1 a b (64 - Lmin - (5 - 2 * c)) hb2 (by omega)
          exact ⟨x, hx, y, hy, 1, le_rfl, 6, by omega, by omega⟩
    · have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl <;> rcases hc with rfl | rfl
      · have ha : a = 1 ∨ a = 3 := by omega
        rcases ha with rfl | rfl
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 2, by omega, by omega⟩
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 3, by omega, by omega⟩
      · have ha : a = 1 ∨ a = 3 := by omega
        rcases ha with rfl | rfl
        · exact ⟨1, by omega, 0, by omega, 0, by omega, 3, by omega, by omega⟩
        · exact ⟨2, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      · have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, 0, by omega, 1, by omega, 3, by omega, by omega⟩
        · exact ⟨0, by omega, 1, by omega, 0, by omega, 3, by omega, by omega⟩
        · exact ⟨1, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
        · exact ⟨1, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨4, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      · have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, 1, by omega, 1, by omega, 3, by omega, by omega⟩
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 3, by omega, by omega⟩
        · exact ⟨2, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨0, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
        · exact ⟨0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
        · exact ⟨4, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩

/-- MAIN THEOREM 14: Unconditional Closure of ALL Cubic `C_5`-Factor Graphs (Unbounded `n`). -/
theorem erdos_gyarfas_c5_factor {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : FactorGraph ι 5) : HasDyadicCycle G.toSimpleGraph := by
  classical
  by_contra hno
  have hno_chord : ∀ c p, (G.M (c, p)).1 ≠ c := fun c p hc =>
    hno ⟨2, le_rfl, c5_no_chord G c p hc⟩
  have hno_par : ∀ c1 c2 p1 q1, p1 ≠ q1 → (G.M (c1, p1)).1 = c2 → (G.M (c1, q1)).1 ≠ c2 := by
    intro c1 c2 p1 q1 hpq hm1 hm2
    have hcne : c1 ≠ c2 := fun h => hno_chord c1 p1 (by rw [hm1, h])
    let p2 := (G.M (c1, q1)).2
    let q2 := (G.M (c1, p1)).2
    have h1 : G.M (c1, q1) = (c2, p2) := Prod.ext hm2 rfl
    have h2 : G.M (c2, q2) = (c1, p1) := by
      have : (c2, q2) = G.M (c1, p1) := Prod.ext hm1.symm rfl
      rw [this, G.M_invol]
    have hpq2 : p2 ≠ q2 := by
      intro heq
      have : G.M (c1, q1) = G.M (c1, p1) := by
        rw [h1, heq]; exact Prod.ext hm1.symm rfl
      have : (c1, q1) = (c1, p1) := by simpa [G.M_invol] using congrArg G.M this
      exact hpq (congrArg Prod.snd this).symm
    exact hno (c5_no_parallel G c1 c2 hcne p1 q1 p2 q2 hpq hpq2 h1 h2)
  let c0 : ι := Classical.arbitrary ι
  let p0 : Fin 5 := ⟨0, by omega⟩
  let chooseQ : (ℕ → ι × Fin 5) → ℕ → Fin 5 := fun hist t =>
    let cur := hist t
    let o := schedC5 t
    let qp := addPort 5 (by omega) cur.2 o
    let qm := subPort 5 (by omega) cur.2 o
    let cp := (G.M (cur.1, qp)).1
    if (2 ≤ t ∧ cp = (hist (t - 2)).1) ∨ (4 ≤ t ∧ cp = (hist (t - 4)).1) then qm else qp
  let stepW : (ℕ → ι × Fin 5) → ℕ → ι × Fin 5 := fun hist t => G.M ((hist t).1, chooseQ hist t)
  let walk : ℕ → ι × Fin 5 := evalWalk (c0, p0) stepW
  let walkQ : ℕ → Fin 5 := fun t => chooseQ walk t
  have hwalk_succ : ∀ t, walk (t + 1) = G.M ((walk t).1, walkQ t) := by
    intro t
    apply evalWalk_succ (c0, p0) stepW
    intro f g s hfg
    simp only [stepW, chooseQ]
    rw [hfg s (le_refl s), hfg (s - 2) (by omega), hfg (s - 4) (by omega)]
  have hwalk_dist : ∀ t, minDist 5 (walk t).2 (walkQ t) = schedC5 t := by
    intro t
    have ho : schedC5 t = 1 ∨ schedC5 t = 2 := by simp only [schedC5]; split_ifs <;> omega
    have hqp : minDist 5 (walk t).2 (addPort 5 (by omega) (walk t).2 (schedC5 t)) = schedC5 t := by
      have hp := (walk t).2.isLt
      rcases ho with h | h <;> simp [minDist, cwDist, addPort, h] <;> omega
    have hqm : minDist 5 (walk t).2 (subPort 5 (by omega) (walk t).2 (schedC5 t)) = schedC5 t := by
      have hp := (walk t).2.isLt
      rcases ho with h | h <;> simp [minDist, cwDist, subPort, h] <;> omega
    simp only [walkQ, chooseQ]; split_ifs <;> assumption
  have hwalk_pq : ∀ t, (walk t).2 ≠ walkQ t := by
    intro t heq
    have hd := hwalk_dist t; rw [heq] at hd
    have h0 : minDist 5 (walkQ t) (walkQ t) = 0 := by
      simp [minDist, cwDist]
    have ho : schedC5 t = 1 ∨ schedC5 t = 2 := by simp only [schedC5]; split_ifs <;> omega
    omega
  obtain ⟨i, j, hij, hfeq, hdist⟩ := first_return_minimal (fun t => (walk t).1)
  let r := j - i
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : j = i + 1 := by omega
    have hstep := hwalk_succ i; rw [← hr1] at hstep
    exact hno_chord (walk i).1 (walkQ i) (by rw [← hstep]; exact hfeq.symm)
  have hr_ne35 : r ≠ 3 ∧ r ≠ 5 := by
    let t := j - 1
    have ht_eq : j = t + 1 := by omega
    have hstep := hwalk_succ t; rw [← ht_eq] at hstep
    have hqp_ne_qm : addPort 5 (by omega) (walk t).2 (schedC5 t) ≠
                     subPort 5 (by omega) (walk t).2 (schedC5 t) := by
      intro heq
      have hval := congrArg Fin.val heq
      have hp := (walk t).2.isLt
      have ho : schedC5 t = 1 ∨ schedC5 t = 2 := by simp only [schedC5]; split_ifs <;> omega
      rcases ho with h | h <;> simp [addPort, subPort, h] at hval <;> omega
    have htargets_ne :
        (G.M ((walk t).1, addPort 5 (by omega) (walk t).2 (schedC5 t))).1 ≠
        (G.M ((walk t).1, subPort 5 (by omega) (walk t).2 (schedC5 t))).1 := fun heq =>
      hno_par (walk t).1 _ _ _ hqp_ne_qm rfl heq.symm
    have hbad : ∀ (h35 : r = 3 ∨ r = 5), False := by
      intro h35
      let qp := addPort 5 (by omega) (walk t).2 (schedC5 t)
      let qm := subPort 5 (by omega) (walk t).2 (schedC5 t)
      let cp := (G.M ((walk t).1, qp)).1
      let cm := (G.M ((walk t).1, qm)).1
      have hcond : (2 ≤ t ∧ cp = (walk (t - 2)).1) ∨ (4 ≤ t ∧ cp = (walk (t - 4)).1) := by
        by_contra hnc
        have hqeq : walkQ t = qp := by
          change (if (2 ≤ t ∧ cp = (walk (t - 2)).1) ∨ (4 ≤ t ∧ cp = (walk (t - 4)).1) then qm else qp) = qp
          simp only [hnc, ↓reduceIte]
        have hcp : cp = (walk i).1 := by
          change (G.M ((walk t).1, qp)).1 = (walk i).1
          rw [← hqeq, ← hstep]; exact hfeq.symm
        rcases h35 with hr3 | hr5
        · exact hnc (Or.inl ⟨by omega, by rw [hcp]; congr 2; omega⟩)
        · exact hnc (Or.inr ⟨by omega, by rw [hcp]; congr 2; omega⟩)
      have hqeq : walkQ t = qm := by
        change (if (2 ≤ t ∧ cp = (walk (t - 2)).1) ∨ (4 ≤ t ∧ cp = (walk (t - 4)).1) then qm else qp) = qm
        simp only [hcond, ↓reduceIte]
      have hcm : cm = (walk i).1 := by
        change (G.M ((walk t).1, qm)).1 = (walk i).1
        rw [← hqeq, ← hstep]; exact hfeq.symm
      have ht4 : 4 ≤ t := by
        rcases h35 with hr3 | hr5
        · rcases hcond with ⟨_, hcp2⟩ | ⟨h4, _⟩
          · exfalso; apply htargets_ne; change cp = cm; rw [hcp2, hcm]; congr 2; omega
          · exact h4
        · omega
      have hex_q : ∃ q2 q4 : Fin 5, q2 ≠ q4 ∧
          (G.M ((walk t).1, q2)).1 = (walk (t - 2)).1 ∧
          (G.M ((walk t).1, q4)).1 = (walk (t - 4)).1 := by
        rcases h35 with hr3 | hr5
        · rcases hcond with ⟨_, hcp2⟩ | ⟨_, hcp4⟩
          · exfalso; apply htargets_ne; change cp = cm; rw [hcp2, hcm]; congr 2; omega
          · exact ⟨qm, qp, hqp_ne_qm.symm, by change cm = (walk (t - 2)).1; rw [hcm]; congr 2; omega, hcp4⟩
        · rcases hcond with ⟨_, hcp2⟩ | ⟨_, hcp4⟩
          · exact ⟨qp, qm, hqp_ne_qm, hcp2, by change cm = (walk (t - 4)).1; rw [hcm]; congr 2; omega⟩
          · exfalso; apply htargets_ne; change cp = cm; rw [hcp4, hcm]; congr 2; omega
      obtain ⟨q2, q4, hq24, hm2, hm4⟩ := hex_q
      let c4 : Fin 4 → ι := fun x => match x.1 with
        | 0 => (walk (t - 4)).1
        | 1 => (walk (t - 3)).1
        | 2 => (walk (t - 2)).1
        | _ => (walk t).1
      have hc4_inj : Function.Injective c4 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [c4] at hab ⊢
        all_goals first
          | rfl
          | exact absurd hab (hdist _ _ (by omega) (by omega))
          | exact absurd hab.symm (hdist _ _ (by omega) (by omega))
      let p_at_4 := (G.M ((walk t).1, q4)).2
      let p_at_2 := (G.M ((walk t).1, q2)).2
      let pin4 : Fin 4 → Fin 5 := fun x => match x.1 with
        | 0 => p_at_4
        | 1 => (walk (t - 3)).2
        | 2 => (walk (t - 2)).2
        | _ => q2
      let qout4 : Fin 4 → Fin 5 := fun x => match x.1 with
        | 0 => walkQ (t - 4)
        | 1 => walkQ (t - 3)
        | 2 => p_at_2
        | _ => q4
      have hpq4 : ∀ s : Fin 4, pin4 s ≠ qout4 s := by
        intro s; fin_cases s
        · intro heq
          simp only [pin4, qout4, p_at_4] at heq
          have h1 : G.M ((walk (t - 4)).1, walkQ (t - 4)) = ((walk t).1, q4) := by
            rw [← heq, ← hm4, Prod.mk.eta, G.M_invol]
          have h2 := hwalk_succ (t - 4)
          have h3 : (walk (t - 3)).1 = (walk t).1 := by
            have hidx : t - 4 + 1 = t - 3 := by omega
            rw [← hidx, h2]
            simpa using congrArg Prod.fst h1
          exact hdist (t - 3) t (by omega) (by omega) h3
        · exact hwalk_pq (t - 3)
        · intro heq
          simp only [pin4, qout4, p_at_2] at heq
          have h1 : G.M (walk (t - 2)) = ((walk t).1, q2) := by
            rw [← Prod.mk.eta (p := walk (t - 2)), heq, ← hm2, Prod.mk.eta, G.M_invol]
          have h2 := hwalk_succ (t - 3)
          have h3 : t - 3 + 1 = t - 2 := by omega
          rw [h3] at h2
          have h4 : G.M (walk (t - 2)) = ((walk (t - 3)).1, walkQ (t - 3)) := by rw [h2, G.M_invol]
          have hfst : (walk (t - 3)).1 = (walk t).1 := by simpa using congrArg Prod.fst (h4.symm.trans h1)
          exact hdist (t - 3) t (by omega) (by omega) hfst
        · exact hq24
      have hmatch4 : ∀ s : Fin 4,
          G.M (c4 s, qout4 s) = (c4 ⟨(s.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩,
                                 pin4 ⟨(s.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
        intro s; fin_cases s
        · have h := hwalk_succ (t - 4); have he : t - 4 + 1 = t - 3 := by omega
          rw [he] at h; simpa [c4, pin4, qout4] using h.symm
        · have h := hwalk_succ (t - 3); have he : t - 3 + 1 = t - 2 := by omega
          rw [he] at h; simpa [c4, pin4, qout4] using h.symm
        · simp only [c4, pin4, qout4, p_at_2]
          rw [← hm2, Prod.mk.eta, G.M_invol]
        · simp only [c4, pin4, qout4, p_at_4]
          exact Prod.ext hm4 rfl
      exact hno (c5_no_quotient_c4 G c4 hc4_inj pin4 qout4 hpq4 hmatch4)
    exact ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
  let cyc : Fin r → ι := fun s => (walk (i + s.1)).1
  have hcyc_inj : Function.Injective cyc := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hdist (i + a.1) (i + b.1) (by omega) (by omega) hab
    · exact hdist (i + b.1) (i + a.1) (by omega) (by omega) hab.symm
  let pin : Fin r → Fin 5 := fun s => if s.1 = 0 then (walk j).2 else (walk (i + s.1)).2
  let qout : Fin r → Fin 5 := fun s => walkQ (i + s.1)
  have hpq : ∀ s : Fin r, pin s ≠ qout s := by
    intro s
    by_cases hs : s.1 = 0
    · simp only [pin, qout, hs, ↓reduceIte, Nat.add_zero]
      intro heq
      have hj_eq : j = (j - 1) + 1 := by omega
      have h1 : G.M (walk j) = ((walk (j - 1)).1, walkQ (j - 1)) := by
        have h := hwalk_succ (j - 1); rw [← hj_eq] at h; rw [h, G.M_invol]
      have h2 : walk j = ((walk i).1, walkQ i) := Prod.ext hfeq.symm heq
      rw [h2, ← hwalk_succ i] at h1
      by_cases hlt : i + 1 < j - 1
      · have hfst : (walk (i + 1)).1 = (walk (j - 1)).1 := by simpa using congrArg Prod.fst h1
        exact hdist (i + 1) (j - 1) hlt (by omega) hfst
      · have heq_idx : i + 1 = j - 1 := by omega
        rw [← heq_idx] at h1
        exact hwalk_pq (i + 1) (congrArg Prod.snd h1)
    · simp only [pin, qout, hs, ↓reduceIte]; exact hwalk_pq (i + s.1)
  have hmatch : ∀ s : Fin r,
      G.M (cyc s, qout s) = (cyc ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩,
                             pin ⟨(s.1 + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro s
    by_cases hs : s.1 + 1 < r
    · have hmod : (s.1 + 1) % r = s.1 + 1 := Nat.mod_eq_of_lt hs
      have hne0 : s.1 + 1 ≠ 0 := by omega
      simp only [cyc, pin, qout, hmod, hne0, ↓reduceIte]
      have h := hwalk_succ (i + s.1); have he : i + s.1 + 1 = i + (s.1 + 1) := by omega
      rw [he] at h; exact h.symm
    · have hs_last : s.1 + 1 = r := by omega
      have hmod : (s.1 + 1) % r = 0 := by rw [hs_last, Nat.mod_self]
      simp only [cyc, pin, qout, hmod, ↓reduceIte, Nat.add_zero]
      have h := hwalk_succ (i + s.1); have he : i + s.1 + 1 = j := by omega
      rw [he] at h; rw [← h]; exact Prod.ext hfeq.symm rfl
  let ctrl := Finset.univ.filter (fun s : Fin r => s.1 ≠ 0)
  let A := ctrl.filter (fun s : Fin r => schedC5 (i + s.1) = 1)
  let B := ctrl.filter (fun s : Fin r => schedC5 (i + s.1) = 2)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hunionAB : A ∪ B = ctrl := by
    ext s; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    dsimp only [schedC5]; split_ifs <;> tauto
  have hB_win := count_mod_window (i + 1) (r - 1) 4 3 (by omega) (by omega)
  have hB_card : B.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 4 = 3)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hs0 : s.1 ≠ 0 := (Finset.mem_filter.mp hs.1).2
      have hsc : schedC5 (i + s.1) = 2 := hs.2
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h3 : (i + s.1) % 4 = 3 := by dsimp [schedC5] at hsc; split_ifs at hsc with h; exact h; omega
      have : i + 1 + (s.1 - 1) = i + s.1 := by omega
      rw [this]; exact h3
    · intro s1 hs1 s2 hs2 heq
      have h1 : s1.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs1).1).2
      have h2 : s2.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs2).1).2
      exact Fin.ext (by omega)
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      have ht1 := ht.1
      refine ⟨⟨t + 1, by omega⟩, ?_, by omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      dsimp [schedC5]
      have : i + (t + 1) = i + 1 + t := by omega
      rw [this, ht.2]; simp
  have hctrl_card : ctrl.card = r - 1 := by
    have h1 : (Finset.univ : Finset (Fin r)) = insert ⟨0, by omega⟩ ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
      omega
    have hnot : (⟨0, by omega⟩ : Fin r) ∉ ctrl := by simp [ctrl]
    have hc := congrArg Finset.card h1
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnot] at hc
    omega
  have hAB_sum : A.card + B.card = r - 1 := by
    rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, hctrl_card]
  let s0 : Fin r := ⟨0, by omega⟩
  let c := minDist 5 (pin s0) (qout s0)
  have hc : c = 1 ∨ c = 2 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin s0) (qout s0) (hpq s0)
    simp only [c, minDist]; omega
  have hB_lo : (r - 1) / 4 ≤ B.card := by rw [hB_card]; exact hB_win.1
  have hB_hi : B.card ≤ (r - 1 + 4 - 1) / 4 := by rw [hB_card]; exact hB_win.2
  obtain ⟨x, hx, y, hy, z, hz, e, he, heq_pow⟩ :=
    c5_schedule_1112_dyadic_all_r A.card B.card c hc
      ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
  obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
  let Cz : Finset (Fin r) := if z = 1 then {s0} else ∅
  let S := Ax ∪ By ∪ Cz
  have hlift := lift_from_subset_choices G r hr_ge2 cyc hcyc_inj pin qout hpq hmatch S
  apply hno
  refine ⟨e, he, ?_⟩
  convert hlift using 1
  have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]
    omega
  have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
  rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunionAB, Finset.sum_union hdisjAB]
  have hs0_term : (if s0 ∈ S then 5 - minDist 5 (pin s0) (qout s0) + 1 else minDist 5 (pin s0) (qout s0) + 1) =
      (c + 1) + (5 - 2 * c) * z := by
    have hnotA : s0 ∉ Ax := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_left _ (hAx_sub h))
    have hnotB : s0 ∉ By := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_right _ (hBy_sub h))
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> simp [S, Cz, hnotA, hnotB, c] <;> omega
  have hA_term : ∑ s ∈ A, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
      2 * A.card + 3 * x := by
    have h1 : ∑ s ∈ A, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
        ∑ s ∈ A, (2 + if s ∈ Ax then 3 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 5 (pin s) (qout s) = 1 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotB : s ∉ By := fun h => Finset.disjoint_left.mp hdisjAB hs (hBy_sub h)
      have hnotC : s ∉ Cz := by
        intro h; simp only [Cz] at h; split_ifs at h
        · simp [s0, Fin.ext_iff] at h; omega
        · simp at h
      by_cases htx : s ∈ Ax <;> simp [S, htx, hnotB, hnotC, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAx_sub,
        Finset.sum_const, smul_eq_mul, hAx_card]; ring
  have hB_term : ∑ s ∈ B, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
      3 * B.card + y := by
    have h1 : ∑ s ∈ B, (if s ∈ S then 5 - minDist 5 (pin s) (qout s) + 1 else minDist 5 (pin s) (qout s) + 1) =
        ∑ s ∈ B, (3 + if s ∈ By then 1 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 5 (pin s) (qout s) = 2 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotA : s ∉ Ax := fun h => Finset.disjoint_left.mp hdisjAB (hAx_sub h) hs
      have hnotC : s ∉ Cz := by
        intro h; simp only [Cz] at h; split_ifs at h
        · simp [s0, Fin.ext_iff] at h; omega
        · simp at h
      by_cases hty : s ∈ By <;> simp [S, hty, hnotA, hnotC, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBy_sub,
        Finset.sum_const, smul_eq_mul, hBy_card]; ring
  rw [hs0_term, hA_term, hB_term]
  omega


end E64Wave9Agent4
