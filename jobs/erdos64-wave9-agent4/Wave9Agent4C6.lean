import Wave9Agent4Core

namespace E64Wave9Agent4
open Finset BigOperators

/-! ### Section 5: THEOREM 2 — Unconditional Closure of ALL Bipartite Cubic `C_6`-Factor Graphs -/

/-- Helper: in any bipartite `C_{2m}`-factor graph, two ports on the same cycle have the same
    2-coloring iff their `minDist` is even. -/
lemma bipartite_same_cycle_color {ι : Type*} {k : ℕ} (G : FactorGraph ι k) (hk_even : Even k)
    (col : ι × Fin k → Bool) (hcol : ∀ u v, G.toSimpleGraph.Adj u v → col u ≠ col v)
    (c : ι) (p q : Fin k) :
    col (c, p) = col (c, q) ↔ Even (minDist k p q) := by
  have hk0 : 0 < k := by have := G.hk; omega
  have hstep : ∀ j : ℕ, col (c, addPort k hk0 p j) = if Even j then col (c, p) else !(col (c, p)) := by
    intro j
    induction j with
    | zero => simp [addPort, Fin.ext_iff, Nat.mod_eq_of_lt p.isLt]
    | succ j ih =>
      have ha : G.toSimpleGraph.Adj (c, addPort k hk0 p j) (c, addPort k hk0 p (j + 1)) := by
        simpa [arcVertex] using arcVertex_adj_step G c p false j
      have hne := hcol _ _ ha
      rw [ih] at hne
      by_cases hj : Even j
      · have hodd : ¬ Even (j + 1) := by rcases hj with ⟨m, rfl⟩; intro ⟨m', hm'⟩; omega
        simp only [hj, ↓reduceIte] at hne; simp only [hodd, ↓reduceIte]
        cases h0 : col (c, p) <;> cases h1 : col (c, addPort k hk0 p (j + 1)) <;> simp_all
      · have hev : Even (j + 1) := by
          rcases Nat.even_or_odd j with h | ⟨m, rfl⟩
          · exact absurd h hj
          · exact ⟨m + 1, by omega⟩
        simp only [hj, ↓reduceIte] at hne; simp only [hev, ↓reduceIte]
        cases h0 : col (c, p) <;> cases h1 : col (c, addPort k hk0 p (j + 1)) <;> simp_all
  have hq_eq : addPort k hk0 p (cwDist k p q) = q := by
    by_cases hpq : p = q
    · subst hpq; simp [cwDist, addPort, Fin.ext_iff, Nat.mod_eq_of_lt p.isLt]
    · simpa [arcVertex] using arcVertex_end k hk0 p q hpq false
  have hpar_min : Even (minDist k p q) ↔ Even (cwDist k p q) := by
    rcases hk_even with ⟨m, rfl⟩
    simp only [minDist]
    by_cases h : cwDist (m + m) p q ≤ m + m - cwDist (m + m) p q
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega)]
      have hlt : cwDist (m + m) p q < m + m := by
        simp only [cwDist]; exact Nat.mod_lt _ (by omega)
      constructor <;> (intro ⟨a, ha⟩; exact ⟨m - a, by omega⟩)
  rw [hpar_min]
  conv_lhs => rw [← hq_eq, hstep (cwDist k p q)]
  by_cases h : Even (cwDist k p q)
  · simp only [h, ↓reduceIte, iff_true]
  · simp only [h, ↓reduceIte, iff_false]
    cases col (c, p) <;> decide

/-- Theorem 15: Any chord inside a `C_6` of a bipartite `FactorGraph ι 6` yields a `C_4`. -/
theorem bip_c6_no_chord {ι : Type*} (G : FactorGraph ι 6) (hbip : IsBipartite G.toSimpleGraph)
    (c : ι) (p : Fin 6) (hchord : (G.M (c, p)).1 = c) :
    HasSimpleCycle G.toSimpleGraph 4 := by
  have hshort := chord_gives_short_cycle G c p hchord
  have heven := bipartite_cycle_even G.toSimpleGraph hbip _ hshort
  have hge3 := hshort.1
  have hd_le : minDist 6 p (G.M (c, p)).2 ≤ 3 := by simp only [minDist]; omega
  have heq : minDist 6 p (G.M (c, p)).2 + 1 = 4 := by
    rcases heven with ⟨m, hm⟩; omega
  rwa [heq] at hshort

/-- Theorem 16: In a bipartite `C_6`-factor graph, if two ports at distance 2 on `c1` both
    match to `c2` (`c1 ≠ c2`), then `G` contains a `C_8`. -/
theorem bip_c6_dist2_parallel_c8 {ι : Type*} (G : FactorGraph ι 6)
    (hbip : IsBipartite G.toSimpleGraph) (c1 c2 : ι) (hne : c1 ≠ c2)
    (p1 q1 : Fin 6) (hd1 : minDist 6 p1 q1 = 2)
    (hm1 : (G.M (c1, q1)).1 = c2) (hm2 : (G.M (c1, p1)).1 = c2) :
    HasSimpleCycle G.toSimpleGraph 8 := by
  rcases hbip with ⟨col, hcol⟩
  let p2 := (G.M (c1, q1)).2
  let q2 := (G.M (c1, p1)).2
  have hpq1 : p1 ≠ q1 := by
    intro h; subst h; simp [minDist, cwDist] at hd1
  have hM1 : G.M (c1, q1) = (c2, p2) := Prod.ext hm1 rfl
  have hM2 : G.M (c2, q2) = (c1, p1) := by
    have : (c2, q2) = G.M (c1, p1) := Prod.ext hm2.symm rfl
    rw [this, G.M_invol]
  have hpq2 : p2 ≠ q2 := by
    intro heq
    have h1 : G.M (c1, q1) = G.M (c1, p1) := by rw [hM1, heq]; exact Prod.ext hm2.symm rfl
    have h2 : (c1, q1) = (c1, p1) := by simpa [G.M_invol] using congrArg G.M h1
    exact hpq1 (congrArg Prod.snd h2).symm
  -- Since `minDist 6 p1 q1 = 2` (even), `col (c1, p1) = col (c1, q1)`, hence `col (c2, q2) = col (c2, p2)`,
  -- hence `minDist 6 p2 q2` is even and nonzero (`p2 ≠ q2`), so `minDist 6 p2 q2 = 2`!
  have hcol1 : col (c1, p1) = col (c1, q1) :=
    (bipartite_same_cycle_color G ⟨3, rfl⟩ col hcol c1 p1 q1).mpr ⟨1, by omega⟩
  have hne_m1 : col (c1, q1) ≠ col (c2, p2) := hcol _ _ (Or.inr hM1)
  have hne_m2 : col (c2, q2) ≠ col (c1, p1) := hcol _ _ (Or.inr hM2)
  have hcol2 : col (c2, p2) = col (c2, q2) := by
    cases h0 : col (c1, p1) <;> cases h1 : col (c2, p2) <;> cases h2 : col (c2, q2) <;> simp_all
  have heven2 : Even (minDist 6 p2 q2) :=
    (bipartite_same_cycle_color G ⟨3, rfl⟩ col hcol c2 p2 q2).mp hcol2
  have hd2 : minDist 6 p2 q2 = 2 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt p2 q2 hpq2
    rcases heven2 with ⟨m, hm⟩
    simp only [minDist] at hm ⊢; omega
  let cyc : Fin 2 → ι := ![c1, c2]
  have hcyc : Function.Injective cyc := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [cyc]
  let pin : Fin 2 → Fin 6 := ![p1, p2]
  let qout : Fin 2 → Fin 6 := ![q1, q2]
  have hpq : ∀ t, pin t ≠ qout t := by intro t; fin_cases t <;> assumption
  have hmatch : ∀ t : Fin 2,
      G.M (cyc t, qout t) = (cyc ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩,
                             pin ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩) := by
    intro t; fin_cases t <;> simpa [cyc, pin, qout]
  have h := lift_from_subset_choices G 2 le_rfl cyc hcyc pin qout hpq hmatch {1}
  convert h using 1
  simp [Fin.sum_univ_two, pin, qout, hd1, hd2]

def schedC6 (t : ℕ) : ℕ :=
  if t % 2 = 0 then 1 else 2

/-- Theorem 17: `[1, 2]` lift spectrum on bipartite `C_6` hits a power of 2 for all `r ≥ 3`. -/
theorem bip_c6_schedule_12_dyadic_all_r (a b c : ℕ)
    (hc : c = 1 ∨ c = 2 ∨ c = 3)
    (hbal : a ≤ b + 1 ∧ b ≤ a + 1)
    (hr_ge3 : 2 ≤ a + b)
    (heven : Even (2 * a + 3 * b + (c + 1))) :
    ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * a + 3 * b + (c + 1) + 4 * x + 2 * y + (6 - 2 * c) * z = 2 ^ e := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  let Lmin := 2 * a + 3 * b + (c + 1)
  let Lmax := 6 * a + 5 * b + (7 - c)
  by_cases hb6 : 6 ≤ b
  · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) (by omega)
    have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]; ring⟩
    by_cases hle : 2 ^ e - Lmin ≤ 4 * a + 2 * b
    · have hev_diff : Even (2 ^ e - Lmin) := by
        rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := frob_4_2 a b (2 ^ e - Lmin) hb1 hev_diff hle
      exact ⟨x, hx, y, hy, 0, by omega, e, he, by omega⟩
    · have hev_diff : Even (2 ^ e - Lmin - (6 - 2 * c)) := by
        rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (3 - c), by omega⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := frob_4_2 a b (2 ^ e - Lmin - (6 - 2 * c)) hb1 hev_diff (by omega)
      exact ⟨x, hx, y, hy, 1, le_rfl, e, he, by omega⟩
  · -- Finite case: 1 ≤ b ≤ 5, a ∈ [b-1, b+1]. Every single case hits 8, 16, 32, or 64!
    have ⟨m, hm⟩ := heven
    have hhit : (Lmin ≤ 8 ∧ 8 ≤ Lmax) ∨ (Lmin ≤ 16 ∧ 16 ≤ Lmax) ∨
                (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by omega
    have hsolve : ∀ (e : ℕ), 2 ≤ e → Lmin ≤ 2 ^ e → 2 ^ e ≤ Lmax →
        ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧
          2 * a + 3 * b + (c + 1) + 4 * x + 2 * y + (6 - 2 * c) * z = 2 ^ e' := by
      intro e he h1 h2
      have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
        have : e = (e - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]; ring⟩
      by_cases hle : 2 ^ e - Lmin ≤ 4 * a + 2 * b
      · have hev_diff : Even (2 ^ e - Lmin) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := frob_4_2 a b (2 ^ e - Lmin) hb1 hev_diff hle
        exact ⟨x, hx, y, hy, 0, by omega, e, he, by omega⟩
      · have hev_diff : Even (2 ^ e - Lmin - (6 - 2 * c)) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (3 - c), by omega⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := frob_4_2 a b (2 ^ e - Lmin - (6 - 2 * c)) hb1 hev_diff (by omega)
        exact ⟨x, hx, y, hy, 1, le_rfl, e, he, by omega⟩
    rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsolve 3 (by omega) h1 h2
    · exact hsolve 4 (by omega) h1 h2
    · exact hsolve 5 (by omega) h1 h2
    · exact hsolve 6 (by omega) h1 h2

/-- MAIN THEOREM 18: Unconditional Closure of ALL Bipartite Cubic `C_6`-Factor Graphs (Unbounded `n`). -/
theorem erdos_gyarfas_bip_c6_factor {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : FactorGraph ι 6) (hbip : IsBipartite G.toSimpleGraph) :
    HasDyadicCycle G.toSimpleGraph := by
  classical
  by_contra hno
  have hno_chord : ∀ c p, (G.M (c, p)).1 ≠ c := fun c p hc =>
    hno ⟨2, le_rfl, bip_c6_no_chord G hbip c p hc⟩
  let c0 : ι := Classical.arbitrary ι
  let p0 : Fin 6 := ⟨0, by omega⟩
  -- At step t, choose qp = p + o_t unless t ≥ 1 and (G.M (c, qp)).1 = hist (t-1), in which case choose qm = p - o_t!
  let chooseQ : (ℕ → ι × Fin 6) → ℕ → Fin 6 := fun hist t =>
    let cur := hist t
    let o := schedC6 t
    let qp := addPort 6 (by omega) cur.2 o
    let qm := subPort 6 (by omega) cur.2 o
    if 1 ≤ t ∧ (G.M (cur.1, qp)).1 = (hist (t - 1)).1 then qm else qp
  let stepW : (ℕ → ι × Fin 6) → ℕ → ι × Fin 6 := fun hist t => G.M ((hist t).1, chooseQ hist t)
  let walk : ℕ → ι × Fin 6 := evalWalk (c0, p0) stepW
  let walkQ : ℕ → Fin 6 := fun t => chooseQ walk t
  have hwalk_succ : ∀ t, walk (t + 1) = G.M ((walk t).1, walkQ t) := by
    intro t
    apply evalWalk_succ (c0, p0) stepW
    intro f g s hfg
    simp only [stepW, chooseQ]
    rw [hfg s (le_refl s), hfg (s - 1) (by omega)]
  have hwalk_dist : ∀ t, minDist 6 (walk t).2 (walkQ t) = schedC6 t := by
    intro t
    have ho : schedC6 t = 1 ∨ schedC6 t = 2 := by simp only [schedC6]; split_ifs <;> omega
    have hqp : minDist 6 (walk t).2 (addPort 6 (by omega) (walk t).2 (schedC6 t)) = schedC6 t := by
      have hp := (walk t).2.isLt
      rcases ho with h | h <;> simp [minDist, cwDist, addPort, h] <;> omega
    have hqm : minDist 6 (walk t).2 (subPort 6 (by omega) (walk t).2 (schedC6 t)) = schedC6 t := by
      have hp := (walk t).2.isLt
      rcases ho with h | h <;> simp [minDist, cwDist, subPort, h] <;> omega
    simp only [walkQ, chooseQ]; split_ifs <;> assumption
  have hwalk_pq : ∀ t, (walk t).2 ≠ walkQ t := by
    intro t heq
    have hd := hwalk_dist t; rw [heq] at hd
    have h0 : minDist 6 (walkQ t) (walkQ t) = 0 := by
      simp [minDist, cwDist]
    have ho : schedC6 t = 1 ∨ schedC6 t = 2 := by simp only [schedC6]; split_ifs <;> omega
    omega
  obtain ⟨i, j, hij, hfeq, hdist⟩ := first_return_minimal (fun t => (walk t).1)
  let r := j - i
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : j = i + 1 := by omega
    have hstep := hwalk_succ i; rw [← hr1] at hstep
    exact hno_chord (walk i).1 (walkQ i) (by rw [← hstep]; exact hfeq.symm)
  -- Prove `r ≥ 3`: cannot be `r = 2`, because if `r = 2` then BOTH `qp` and `qm` at `t = j - 1`
  -- map to `(walk (t-1)).1`, and `minDist 6 qp qm = 2`, forcing `C_8` via `bip_c6_dist2_parallel_c8`!
  have hr_ge3 : 3 ≤ r := by
    by_contra hlt
    have hr2 : r = 2 := by omega
    let t := j - 1
    have ht_eq : j = t + 1 := by omega
    have hi_eq : i = t - 1 := by omega
    have ht1 : 1 ≤ t := by omega
    have hstep := hwalk_succ t; rw [← ht_eq] at hstep
    let qp := addPort 6 (by omega) (walk t).2 (schedC6 t)
    let qm := subPort 6 (by omega) (walk t).2 (schedC6 t)
    have hcond : (G.M ((walk t).1, qp)).1 = (walk (t - 1)).1 := by
      by_contra hnc
      have hqeq : walkQ t = qp := by
        change (if 1 ≤ t ∧ (G.M ((walk t).1, qp)).1 = (walk (t - 1)).1 then qm else qp) = qp
        simp only [ht1, hnc, and_false, ↓reduceIte]
      apply hnc
      rw [← hqeq, ← hstep, ← hi_eq]; exact hfeq.symm
    have hqeq : walkQ t = qm := by
      change (if 1 ≤ t ∧ (G.M ((walk t).1, qp)).1 = (walk (t - 1)).1 then qm else qp) = qm
      simp only [ht1, hcond, and_true, ↓reduceIte]
    have hcm : (G.M ((walk t).1, qm)).1 = (walk (t - 1)).1 := by
      rw [← hqeq, ← hstep, ← hi_eq]; exact hfeq.symm
    have hd_pm : minDist 6 qp qm = 2 := by
      have hp := (walk t).2.isLt
      have ho : schedC6 t = 1 ∨ schedC6 t = 2 := by simp only [schedC6]; split_ifs <;> omega
      rcases ho with h | h <;> simp [qp, qm, addPort, subPort, minDist, cwDist, h] <;> omega
    have hcne : (walk t).1 ≠ (walk (t - 1)).1 := fun h =>
      hno_chord (walk t).1 qp (by rw [hcond, h])
    exact hno ⟨3, by omega, bip_c6_dist2_parallel_c8 G hbip (walk t).1 (walk (t - 1)).1 hcne qp qm hd_pm hcm hcond⟩
  let cyc : Fin r → ι := fun s => (walk (i + s.1)).1
  have hcyc_inj : Function.Injective cyc := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hdist (i + a.1) (i + b.1) (by omega) (by omega) hab
    · exact hdist (i + b.1) (i + a.1) (by omega) (by omega) hab.symm
  let pin : Fin r → Fin 6 := fun s => if s.1 = 0 then (walk j).2 else (walk (i + s.1)).2
  let qout : Fin r → Fin 6 := fun s => walkQ (i + s.1)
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
      have hfst : (walk (i + 1)).1 = (walk (j - 1)).1 := by simpa using congrArg Prod.fst h1
      exact hdist (i + 1) (j - 1) (by omega) (by omega) hfst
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
  let A := ctrl.filter (fun s : Fin r => schedC6 (i + s.1) = 1)
  let B := ctrl.filter (fun s : Fin r => schedC6 (i + s.1) = 2)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hunionAB : A ∪ B = ctrl := by
    ext s; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    dsimp only [schedC6]; split_ifs <;> tauto
  have hA_win := count_mod_window (i + 1) (r - 1) 2 0 (by omega) (by omega)
  have hA_card : A.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 2 = 0)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hs0 : s.1 ≠ 0 := (Finset.mem_filter.mp hs.1).2
      have hsc : schedC6 (i + s.1) = 1 := hs.2
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h0 : (i + s.1) % 2 = 0 := by dsimp [schedC6] at hsc; split_ifs at hsc with h; exact h; omega
      have : i + 1 + (s.1 - 1) = i + s.1 := by omega
      rw [this]; exact h0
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
      dsimp [schedC6]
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
  let c := minDist 6 (pin s0) (qout s0)
  have hc : c = 1 ∨ c = 2 ∨ c = 3 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin s0) (qout s0) (hpq s0)
    simp only [c, minDist]; omega
  -- All-short lift (S = ∅) has length `2 * A.card + 3 * B.card + (c + 1)`, which MUST be even by bipartiteness!
  have hall_short : HasSimpleCycle G.toSimpleGraph (2 * A.card + 3 * B.card + (c + 1)) := by
    have h := lift_from_subset_choices G r (by omega) cyc hcyc_inj pin qout hpq hmatch ∅
    convert h using 1
    have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]
      omega
    have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
    rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunionAB, Finset.sum_union hdisjAB]
    have hA0 : ∑ s ∈ A, (if s ∈ (∅ : Finset (Fin r)) then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) = 2 * A.card := by
      have : ∑ s ∈ A, (minDist 6 (pin s) (qout s) + 1) = ∑ _s ∈ A, 2 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have hB0 : ∑ s ∈ B, (if s ∈ (∅ : Finset (Fin r)) then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) = 3 * B.card := by
      have : ∑ s ∈ B, (minDist 6 (pin s) (qout s) + 1) = ∑ _s ∈ B, 3 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    rw [hA0, hB0]; simp [c]; ring
  have heven_min : Even (2 * A.card + 3 * B.card + (c + 1)) :=
    bipartite_cycle_even G.toSimpleGraph hbip _ hall_short
  have hA_lo : (r - 1) / 2 ≤ A.card := by rw [hA_card]; exact hA_win.1
  have hA_hi : A.card ≤ (r - 1 + 2 - 1) / 2 := by rw [hA_card]; exact hA_win.2
  obtain ⟨x, hx, y, hy, z, hz, e, he, heq_pow⟩ :=
    bip_c6_schedule_12_dyadic_all_r A.card B.card c hc
      ⟨by omega, by omega⟩ (by omega) heven_min
  obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
  let Cz : Finset (Fin r) := if z = 1 then {s0} else ∅
  let S := Ax ∪ By ∪ Cz
  have hlift := lift_from_subset_choices G r (by omega) cyc hcyc_inj pin qout hpq hmatch S
  apply hno
  refine ⟨e, he, ?_⟩
  convert hlift using 1
  have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]
    omega
  have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
  rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunionAB, Finset.sum_union hdisjAB]
  have hs0_term : (if s0 ∈ S then 6 - minDist 6 (pin s0) (qout s0) + 1 else minDist 6 (pin s0) (qout s0) + 1) =
      (c + 1) + (6 - 2 * c) * z := by
    have hnotA : s0 ∉ Ax := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_left _ (hAx_sub h))
    have hnotB : s0 ∉ By := fun h => hs0_not_ctrl (hunionAB ▸ Finset.mem_union_right _ (hBy_sub h))
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> simp [S, Cz, hnotA, hnotB, c] <;> omega
  have hA_term : ∑ s ∈ A, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
      2 * A.card + 4 * x := by
    have h1 : ∑ s ∈ A, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
        ∑ s ∈ A, (2 + if s ∈ Ax then 4 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 6 (pin s) (qout s) = 1 := by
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
  have hB_term : ∑ s ∈ B, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
      3 * B.card + 2 * y := by
    have h1 : ∑ s ∈ B, (if s ∈ S then 6 - minDist 6 (pin s) (qout s) + 1 else minDist 6 (pin s) (qout s) + 1) =
        ∑ s ∈ B, (3 + if s ∈ By then 2 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 6 (pin s) (qout s) = 2 := by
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
