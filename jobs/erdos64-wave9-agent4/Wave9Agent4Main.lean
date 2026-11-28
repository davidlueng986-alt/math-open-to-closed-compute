import Wave9Agent4Core
import Wave9Agent4C5
import Wave9Agent4C6

namespace E64Wave9Agent4
open Finset BigOperators

/-! ### Section 6: Exact Arithmetic Spectra for Bipartite Girth-10, Girth-12, and Girth-14 -/

/-- Theorem 19: Bipartite Girth-10 `C_10`-factor `[1, 2, 3]` lift spectrum hits a power of 2
    for ALL `r ≥ 2` outside the 2 avoided cells `(r=2, n3=1, c=5)` and `(r=3, n1=1, n3=1, c=3)`. -/
theorem bip_c10_schedule_123_dyadic_all_r (n1 n2 n3 c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ 5)
    (hbal : n1 ≤ n2 + 1 ∧ n2 ≤ n1 + 1 ∧ n2 ≤ n3 + 1 ∧ n3 ≤ n2 + 1 ∧ n1 ≤ n3 + 1 ∧ n3 ≤ n1 + 1)
    (hr_ge2 : 1 ≤ n1 + n2 + n3)
    (heven : Even (2 * n1 + 3 * n2 + 4 * n3 + (c + 1)))
    (hgirth10 : 10 ≤ 2 * n1 + 3 * n2 + 4 * n3 + (c + 1))
    (hnot_bad1 : ¬ (n1 = 0 ∧ n2 = 0 ∧ n3 = 1 ∧ c = 5))
    (hnot_bad2 : ¬ (n1 = 1 ∧ n2 = 0 ∧ n3 = 1 ∧ c = 3)) :
    ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * n1 + 3 * n2 + 4 * n3 + (c + 1) + 8 * x + 6 * y + 4 * z + (10 - 2 * c) * w = 2 ^ e := by
  let Lmin := 2 * n1 + 3 * n2 + 4 * n3 + (c + 1)
  let Lmax := 10 * n1 + 9 * n2 + 8 * n3 + (11 - c)
  by_cases hge2 : 2 ≤ n1 ∧ 2 ≤ n2 ∧ 2 ≤ n3
  · rcases hge2 with ⟨hn1, hn2, hn3⟩
    have hsolve : ∀ (e : ℕ), 2 ≤ e → Lmin + 4 ≤ 2 ^ e → 2 ^ e + 4 ≤ Lmax →
        ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧
          Lmin + 8 * x + 6 * y + 4 * z + (10 - 2 * c) * w = 2 ^ e' := by
      intro e he h1 h2
      have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
        have : e = (e - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]; ring⟩
      by_cases hle : (2 ^ e - Lmin) + 4 ≤ 8 * n1 + 6 * n2 + 4 * n3
      · have hev_diff : Even (2 ^ e - Lmin) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := frob_8_6_4 n1 n2 n3 (2 ^ e - Lmin) hn1 hn2 hn3 hev_diff (by omega) hle
        exact ⟨x, hx, y, hy, z, hz, 0, by omega, e, he, by omega⟩
      · have hev_diff : Even (2 ^ e - Lmin - (10 - 2 * c)) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (5 - c), by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ :=
          frob_8_6_4 n1 n2 n3 (2 ^ e - Lmin - (10 - 2 * c)) hn1 hn2 hn3 hev_diff (by omega) (by omega)
        exact ⟨x, hx, y, hy, z, hz, 1, le_rfl, e, he, by omega⟩
    by_cases hbig : 2 * (Lmin + 4) ≤ Lmax - 4
    · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval (Lmin + 4) (Lmax - 4) (by omega) hbig
      exact hsolve e he h1 (by omega)
    · -- Only small cases with n1, n2, n3 ≥ 2 and Lmax - 4 < 2*(Lmin + 4): here Lmin ≤ 32 ≤ Lmax - 4!
      have hhit32 : Lmin + 4 ≤ 32 ∧ 32 + 4 ≤ Lmax := by omega
      exact hsolve 5 (by omega) hhit32.1 hhit32.2
  · -- Finite small cases: at least one of n1, n2, n3 is ≤ 1, so all are ≤ 2!
    have hsmall : n1 ≤ 2 ∧ n2 ≤ 2 ∧ n3 ≤ 2 := by omega
    -- Exhaustive verification over the tiny box `n1, n2, n3 ∈ {0,1,2}, c ∈ {1..5}`!
    rcases heven with ⟨m, hm⟩
    have hn1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 := by omega
    have hn2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 2 := by omega
    have hn3 : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 := by omega
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases hn1 with rfl | rfl | rfl <;>
    rcases hn2 with rfl | rfl | rfl <;>
    rcases hn3 with rfl | rfl | rfl <;>
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals try (exfalso; exact hnot_bad1 ⟨rfl, rfl, rfl, rfl⟩)
    all_goals try (exfalso; exact hnot_bad2 ⟨rfl, rfl, rfl, rfl⟩)
    all_goals first
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 2, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 2, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 2, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩

/-- Theorem 20: Bipartite Girth-12 `C_12`-factor `[1, 3, 5]` lift spectrum hits a power of 2
    for ALL `r ≥ 2` outside the 3 avoided cells at `r = 3`. -/
theorem bip_c12_schedule_135_dyadic_all_r (n1 n2 n3 c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ 6)
    (hbal : n1 ≤ n2 + 1 ∧ n2 ≤ n1 + 1 ∧ n2 ≤ n3 + 1 ∧ n3 ≤ n2 + 1 ∧ n1 ≤ n3 + 1 ∧ n3 ≤ n1 + 1)
    (hr_ge2 : 1 ≤ n1 + n2 + n3)
    (heven : Even (2 * n1 + 4 * n2 + 6 * n3 + (c + 1)))
    (hgirth12 : 12 ≤ 2 * n1 + 4 * n2 + 6 * n3 + (c + 1))
    (hnot_bad1 : ¬ (n1 = 1 ∧ n2 = 0 ∧ n3 = 1 ∧ c = 3))
    (hnot_bad2 : ¬ (n1 = 1 ∧ n2 = 1 ∧ n3 = 0 ∧ c = 5))
    (hnot_bad3 : ¬ (n1 = 0 ∧ n2 = 1 ∧ n3 = 1 ∧ c = 1)) :
    ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * n1 + 4 * n2 + 6 * n3 + (c + 1) + 10 * x + 6 * y + 2 * z + (12 - 2 * c) * w = 2 ^ e := by
  let Lmin := 2 * n1 + 4 * n2 + 6 * n3 + (c + 1)
  let Lmax := 12 * n1 + 10 * n2 + 8 * n3 + (13 - c)
  by_cases hge : 1 ≤ n2 ∧ 2 ≤ n3
  · rcases hge with ⟨hn2, hn3⟩
    have hsolve : ∀ (e : ℕ), 2 ≤ e → Lmin ≤ 2 ^ e → 2 ^ e ≤ Lmax →
        ∃ x ≤ n1, ∃ y ≤ n2, ∃ z ≤ n3, ∃ w ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧
          Lmin + 10 * x + 6 * y + 2 * z + (12 - 2 * c) * w = 2 ^ e' := by
      intro e he h1 h2
      have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
        have : e = (e - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]; ring⟩
      by_cases hle : 2 ^ e - Lmin ≤ 10 * n1 + 6 * n2 + 2 * n3
      · have hev_diff : Even (2 ^ e - Lmin) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := frob_10_6_2 n1 n2 n3 (2 ^ e - Lmin) hn2 hn3 hev_diff hle
        exact ⟨x, hx, y, hy, z, hz, 0, by omega, e, he, by omega⟩
      · have hev_diff : Even (2 ^ e - Lmin - (12 - 2 * c)) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (6 - c), by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ :=
          frob_10_6_2 n1 n2 n3 (2 ^ e - Lmin - (12 - 2 * c)) hn2 hn3 hev_diff (by omega)
        exact ⟨x, hx, y, hy, z, hz, 1, le_rfl, e, he, by omega⟩
    by_cases hbig : 2 * Lmin ≤ Lmax
    · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) hbig
      exact hsolve e he h1 h2
    · have hhit : (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by omega
      rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsolve 5 (by omega) h1 h2
      · exact hsolve 6 (by omega) h1 h2
  · rcases heven with ⟨m, hm⟩
    have hn1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 := by omega
    have hn2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 2 := by omega
    have hn3 : n3 = 0 ∨ n3 = 1 := by omega
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases hn1 with rfl | rfl | rfl <;>
    rcases hn2 with rfl | rfl | rfl <;>
    rcases hn3 with rfl | rfl <;>
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals try (exfalso; exact hnot_bad1 ⟨rfl, rfl, rfl, rfl⟩)
    all_goals try (exfalso; exact hnot_bad2 ⟨rfl, rfl, rfl, rfl⟩)
    all_goals try (exfalso; exact hnot_bad3 ⟨rfl, rfl, rfl, rfl⟩)
    all_goals first
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 2, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩

/-- Theorem 21: Bipartite Girth-14 `C_14`-factor `[1, 4, 1, 6]` lift spectrum hits a power of 2
    for ALL `r ≥ 2` outside the single count-signature `(n1=1, n4=1, n6=1, c=7)` at `r = 4`. -/
theorem bip_c14_schedule_1416_dyadic_all_r (n1 n4 n6 c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ 7)
    (hbal : n4 ≤ n6 + 1 ∧ n6 ≤ n4 + 1 ∧ n4 + n6 ≤ n1 + 1 ∧ n1 ≤ n4 + n6 + 1)
    (hr_ge2 : 1 ≤ n1 + n4 + n6)
    (heven : Even (2 * n1 + 5 * n4 + 7 * n6 + (c + 1)))
    (hgirth14 : 14 ≤ 2 * n1 + 5 * n4 + 7 * n6 + (c + 1))
    (hnot_bad : ¬ (n1 = 1 ∧ n4 = 1 ∧ n6 = 1 ∧ c = 7)) :
    ∃ x ≤ n1, ∃ y ≤ n4, ∃ z ≤ n6, ∃ w ≤ 1, ∃ e : ℕ, 2 ≤ e ∧
      2 * n1 + 5 * n4 + 7 * n6 + (c + 1) + 12 * x + 6 * y + 2 * z + (14 - 2 * c) * w = 2 ^ e := by
  let Lmin := 2 * n1 + 5 * n4 + 7 * n6 + (c + 1)
  let Lmax := 14 * n1 + 11 * n4 + 9 * n6 + (15 - c)
  by_cases hge : 1 ≤ n4 ∧ 2 ≤ n6
  · rcases hge with ⟨hn4, hn6⟩
    have hsolve : ∀ (e : ℕ), 2 ≤ e → Lmin ≤ 2 ^ e → 2 ^ e ≤ Lmax →
        ∃ x ≤ n1, ∃ y ≤ n4, ∃ z ≤ n6, ∃ w ≤ 1, ∃ e' : ℕ, 2 ≤ e' ∧
          Lmin + 12 * x + 6 * y + 2 * z + (14 - 2 * c) * w = 2 ^ e' := by
      intro e he h1 h2
      have hev_pow : Even (2 ^ e) := ⟨2 ^ (e - 1), by
        have : e = (e - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]; ring⟩
      by_cases hle : 2 ^ e - Lmin ≤ 12 * n1 + 6 * n4 + 2 * n6
      · have hev_diff : Even (2 ^ e - Lmin) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := frob_12_6_2 n1 n4 n6 (2 ^ e - Lmin) hn4 hn6 hev_diff hle
        exact ⟨x, hx, y, hy, z, hz, 0, by omega, e, he, by omega⟩
      · have hev_diff : Even (2 ^ e - Lmin - (14 - 2 * c)) := by
          rcases hev_pow with ⟨u, hu⟩; rcases heven with ⟨v, hv⟩; exact ⟨u - v - (7 - c), by omega⟩
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ :=
          frob_12_6_2 n1 n4 n6 (2 ^ e - Lmin - (14 - 2 * c)) hn4 hn6 hev_diff (by omega)
        exact ⟨x, hx, y, hy, z, hz, 1, le_rfl, e, he, by omega⟩
    by_cases hbig : 2 * Lmin ≤ Lmax
    · obtain ⟨e, he, h1, h2⟩ := dyadic_in_doubling_interval Lmin Lmax (by omega) hbig
      exact hsolve e he h1 h2
    · have hhit : (Lmin ≤ 32 ∧ 32 ≤ Lmax) ∨ (Lmin ≤ 64 ∧ 64 ≤ Lmax) := by omega
      rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsolve 5 (by omega) h1 h2
      · exact hsolve 6 (by omega) h1 h2
  · rcases heven with ⟨m, hm⟩
    have hn4 : n4 = 0 ∨ n4 = 1 ∨ n4 = 2 := by omega
    have hn6 : n6 = 0 ∨ n6 = 1 := by omega
    have hn1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 ∨ n1 = 3 ∨ n1 = 4 := by omega
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases hn4 with rfl | rfl | rfl <;>
    rcases hn6 with rfl | rfl <;>
    rcases hn1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    all_goals try (exfalso; exact hnot_bad ⟨rfl, rfl, rfl, rfl⟩)
    all_goals first
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 1, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 0, by omega, 4, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 0, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨0, by omega, 1, by omega, 1, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 0, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 0, by omega, 0, by omega, 1, by omega, 5, by omega, by omega⟩
      | exact ⟨1, by omega, 2, by omega, 1, by omega, 1, by omega, 6, by omega, by omega⟩
      | exact ⟨2, by omega, 1, by omega, 0, by omega, 1, by omega, 6, by omega, by omega⟩

/-! ### Section 7: MAIN THEOREM 22 — Unconditional Closure of ALL Bipartite Girth-14 `C_14`-Factor Graphs -/

def schedC14 (t : ℕ) : ℕ :=
  if t % 4 = 1 then 4 else if t % 4 = 3 then 6 else 1

/-- MAIN THEOREM 22: Unconditional Closure of ALL Bipartite Girth-14 `C_14`-Factor Graphs
    (Unbounded `n`, Arbitrary Expansion). Uses pure injectivity of `G.M` to dodge the unique
    antipodal port `c = 7` at `r = 4`! -/
theorem erdos_gyarfas_bip_c14_girth14 {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : FactorGraph ι 14) (hbip : IsBipartite G.toSimpleGraph)
    (hgirth : HasGirthAtLeast G.toSimpleGraph 14) :
    HasDyadicCycle G.toSimpleGraph := by
  classical
  by_contra hno
  have hno_chord : ∀ c p, (G.M (c, p)).1 ≠ c := girth_no_chord G (by omega) hgirth
  let c0 : ι := Classical.arbitrary ι
  let p0 : Fin 14 := ⟨0, by omega⟩
  -- At step t, dodge the UNIQUE antipodal vertex `(hist_c (t-3), addPort 14 (hist_q (t-3)) 7)` when t ≥ 3!
  let chooseQ : (ℕ → (ι × Fin 14) × Fin 14) → ℕ → ι → Fin 14 → Fin 14 := fun hist t c p =>
    let o := schedC14 t
    let qp := addPort 14 (by omega) p o
    let qm := subPort 14 (by omega) p o
    if 3 ≤ t ∧ G.M (c, qp) = ((hist (t - 3)).1.1, addPort 14 (by omega) (hist (t - 3)).2 7)
    then qm else qp
  let initSt : (ι × Fin 14) × Fin 14 := ((c0, p0), addPort 14 (by omega) p0 (schedC14 0))
  let stepSt : (ℕ → (ι × Fin 14) × Fin 14) → ℕ → (ι × Fin 14) × Fin 14 := fun hist t =>
    let prev := hist t
    let cur := G.M (prev.1.1, prev.2)
    (cur, chooseQ hist (t + 1) cur.1 cur.2)
  let state : ℕ → (ι × Fin 14) × Fin 14 := evalWalk initSt stepSt
  let walk : ℕ → ι × Fin 14 := fun t => (state t).1
  let walkQ : ℕ → Fin 14 := fun t => (state t).2
  have hstate_succ : ∀ t, state (t + 1) = stepSt state t := by
    intro t
    apply evalWalk_succ initSt stepSt
    intro f g s hfg
    simp only [stepSt, chooseQ]
    rw [hfg s (le_refl s), hfg (s + 1 - 3) (by omega)]
  have hwalk_succ : ∀ t, walk (t + 1) = G.M ((walk t).1, walkQ t) := by
    intro t; simp only [walk, walkQ, hstate_succ t, stepSt]
  have hwalkQ_succ : ∀ t,
      walkQ (t + 1) = chooseQ state (t + 1) (walk (t + 1)).1 (walk (t + 1)).2 := by
    intro t; simp only [walkQ, walk, hstate_succ t, stepSt]
  have hwalk_dist : ∀ t, minDist 14 (walk t).2 (walkQ t) = schedC14 t := by
    intro t
    have ho : schedC14 t = 1 ∨ schedC14 t = 4 ∨ schedC14 t = 6 := by
      simp only [schedC14]; split_ifs <;> omega
    have hqp : minDist 14 (walk t).2 (addPort 14 (by omega) (walk t).2 (schedC14 t)) = schedC14 t := by
      have hp := (walk t).2.isLt
      rcases ho with h | h | h <;> simp [minDist, cwDist, addPort, h] <;> omega
    have hqm : minDist 14 (walk t).2 (subPort 14 (by omega) (walk t).2 (schedC14 t)) = schedC14 t := by
      have hp := (walk t).2.isLt
      rcases ho with h | h | h <;> simp [minDist, cwDist, subPort, h] <;> omega
    cases t with
    | zero =>
      have hw0 : walk 0 = (c0, p0) := rfl
      have hq0 : walkQ 0 = addPort 14 (by omega) p0 (schedC14 0) := rfl
      rw [hq0]; simpa [hw0] using hqp
    | succ t' =>
      rw [hwalkQ_succ t']; simp only [chooseQ]; split_ifs <;> assumption
  have hwalk_pq : ∀ t, (walk t).2 ≠ walkQ t := by
    intro t heq
    have hd := hwalk_dist t; rw [heq] at hd
    have h0 : minDist 14 (walkQ t) (walkQ t) = 0 := by
      simp [minDist, cwDist]
    have ho : schedC14 t = 1 ∨ schedC14 t = 4 ∨ schedC14 t = 6 := by
      simp only [schedC14]; split_ifs <;> omega
    omega
  obtain ⟨i, j, hij, hfeq, hdist⟩ := first_return_minimal (fun t => (walk t).1)
  let r := j - i
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : j = i + 1 := by omega
    have hstep := hwalk_succ i; rw [← hr1] at hstep
    exact hno_chord (walk i).1 (walkQ i) (by rw [← hstep]; exact hfeq.symm)
  let cyc : Fin r → ι := fun s => (walk (i + s.1)).1
  have hcyc_inj : Function.Injective cyc := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hdist (i + a.1) (i + b.1) (by omega) (by omega) hab
    · exact hdist (i + b.1) (i + a.1) (by omega) (by omega) hab.symm
  let pin : Fin r → Fin 14 := fun s => if s.1 = 0 then (walk j).2 else (walk (i + s.1)).2
  let qout : Fin r → Fin 14 := fun s => walkQ (i + s.1)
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
  -- Prove that `(r = 4 ∧ c = 7)` is IMPOSSIBLE by pure injectivity of `G.M`!
  let s0 : Fin r := ⟨0, by omega⟩
  let c := minDist 14 (pin s0) (qout s0)
  have hnot_r4c7 : ¬ (r = 4 ∧ c = 7) := by
    rintro ⟨hr4, hc7⟩
    let t := j - 1
    have ht_eq : j = t + 1 := by omega
    have hi_eq : i = t - 3 := by omega
    have ht3 : 3 ≤ t := by omega
    have hstep := hwalk_succ t; rw [← ht_eq] at hstep
    -- Since `c = minDist 14 (walk j).2 (walkQ i) = 7`, `(walk j).2 = addPort 14 (walkQ i) 7`!
    have hantip : (walk j).2 = addPort 14 (by omega) (walkQ i) 7 := by
      have hp := (walk j).2.isLt; have hq := (walkQ i).isLt
      have hc7' : minDist 14 (walk j).2 (walkQ i) = 7 := by simpa [c, pin, qout, s0] using hc7
      simp only [minDist, cwDist] at hc7'
      apply Fin.ext; simp only [addPort]; omega
    have hMj : G.M ((walk t).1, walkQ t) = ((walk (t - 3)).1, addPort 14 (by omega) (walkQ (t - 3)) 7) := by
      rw [← hstep, ← hi_eq]
      exact Prod.ext hfeq.symm hantip
    -- Now `t = (t - 1) + 1`, so `walkQ t = chooseQ ... t (walk t).1 (walk t).2`!
    have hqdef : walkQ t = chooseQ state t (walk t).1 (walk t).2 := by
      have ht_pos : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_pos]
      simpa [← ht_pos] using hwalkQ_succ (t - 1)
    let qp := addPort 14 (by omega) (walk t).2 (schedC14 t)
    let qm := subPort 14 (by omega) (walk t).2 (schedC14 t)
    have hqp_ne_qm : qp ≠ qm := by
      intro heq
      have hval := congrArg Fin.val heq
      have hp := (walk t).2.isLt
      have ho : schedC14 t = 1 ∨ schedC14 t = 4 ∨ schedC14 t = 6 := by
        simp only [schedC14]; split_ifs <;> omega
      rcases ho with h | h | h <;> simp [qp, qm, addPort, subPort, h] at hval <;> omega
    have hcond : G.M ((walk t).1, qp) = ((walk (t - 3)).1, addPort 14 (by omega) (walkQ (t - 3)) 7) := by
      by_contra hnc
      have hqeq : walkQ t = qp := by
        rw [hqdef]
        change (if 3 ≤ t ∧ G.M ((walk t).1, qp) = ((walk (t - 3)).1, addPort 14 (by omega) (walkQ (t - 3)) 7) then qm else qp) = qp
        simp only [ht3, hnc, and_false, ↓reduceIte]
      exact hnc (by rw [← hqeq]; exact hMj)
    have hqeq : walkQ t = qm := by
      rw [hqdef]
      change (if 3 ≤ t ∧ G.M ((walk t).1, qp) = ((walk (t - 3)).1, addPort 14 (by omega) (walkQ (t - 3)) 7) then qm else qp) = qm
      simp only [ht3, hcond, and_true, ↓reduceIte]
    have hMeq : G.M ((walk t).1, qp) = G.M ((walk t).1, qm) := hcond.trans (by rw [← hqeq]; exact hMj.symm)
    have heq_pair : ((walk t).1, qp) = ((walk t).1, qm) := by
      simpa [G.M_invol] using congrArg G.M hMeq
    exact hqp_ne_qm (congrArg Prod.snd heq_pair)
  -- Partition `ctrl` into `N1, N4, N6` and apply `bip_c14_schedule_1416_dyadic_all_r`!
  let ctrl := Finset.univ.filter (fun s : Fin r => s.1 ≠ 0)
  let N1 := ctrl.filter (fun s : Fin r => schedC14 (i + s.1) = 1)
  let N4 := ctrl.filter (fun s : Fin r => schedC14 (i + s.1) = 4)
  let N6 := ctrl.filter (fun s : Fin r => schedC14 (i + s.1) = 6)
  have hdisj14 : Disjoint N1 N4 := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [N1, N4, Finset.mem_filter] at h1 h2; omega
  have hdisj16 : Disjoint N1 N6 := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [N1, N6, Finset.mem_filter] at h1 h2; omega
  have hdisj46 : Disjoint N4 N6 := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [N4, N6, Finset.mem_filter] at h1 h2; omega
  have hunion : N1 ∪ (N4 ∪ N6) = ctrl := by
    ext s; simp only [N1, N4, N6, Finset.mem_union, Finset.mem_filter]
    dsimp only [schedC14]; split_ifs <;> tauto
  have hctrl_card : ctrl.card = r - 1 := by
    have h1 : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]
      omega
    have hnot : s0 ∉ ctrl := by simp [ctrl, s0]
    have hc := congrArg Finset.card h1
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnot] at hc; omega
  have hsum_card : N1.card + N4.card + N6.card = r - 1 := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj14, hdisj16⟩)
    rw [Finset.card_union_of_disjoint hdisj46, hunion, hctrl_card] at h1; omega
  have hN1_win := count_mod_window (i + 1) (r - 1) 2 0 (by omega) (by omega)
  have hN4_win := count_mod_window (i + 1) (r - 1) 4 1 (by omega) (by omega)
  have hN6_win := count_mod_window (i + 1) (r - 1) 4 3 (by omega) (by omega)
  have hN1_card : N1.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 2 = 0)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hs0 : s.1 ≠ 0 := (Finset.mem_filter.mp hs.1).2
      have hsc : schedC14 (i + s.1) = 1 := hs.2
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h0 : (i + s.1) % 2 = 0 := by dsimp [schedC14] at hsc; split_ifs at hsc <;> omega
      have : i + 1 + (s.1 - 1) = i + s.1 := by omega
      rw [this]; exact h0
    · intro s1 hs1 s2 hs2 heq
      have h1 : s1.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs1).1).2
      have h2 : s2.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs2).1).2
      exact Fin.ext (by omega)
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      have ht1 := ht.1; have ht2 := ht.2
      refine ⟨⟨t + 1, by omega⟩, ?_, by omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      dsimp [schedC14]
      have h1 : (i + (t + 1)) % 4 ≠ 1 := by omega
      have h3 : (i + (t + 1)) % 4 ≠ 3 := by omega
      simp [h1, h3]
  have hN4_card : N4.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 4 = 1)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hs0 : s.1 ≠ 0 := (Finset.mem_filter.mp hs.1).2
      have hsc : schedC14 (i + s.1) = 4 := hs.2
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h1 : (i + s.1) % 4 = 1 := by dsimp [schedC14] at hsc; split_ifs at hsc with h; exact h; all_goals omega
      have : i + 1 + (s.1 - 1) = i + s.1 := by omega
      rw [this]; exact h1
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
      dsimp [schedC14]
      have : i + (t + 1) = i + 1 + t := by omega
      rw [this, ht.2]; simp
  have hN6_card : N6.card = ((Finset.range (r - 1)).filter (fun t => (i + 1 + t) % 4 = 3)).card := by
    apply Finset.card_bij (fun s _ => s.1 - 1)
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hs0 : s.1 ≠ 0 := (Finset.mem_filter.mp hs.1).2
      have hsc : schedC14 (i + s.1) = 6 := hs.2
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h3 : (i + s.1) % 4 = 3 := by dsimp [schedC14] at hsc; split_ifs at hsc with h1 h2; omega; exact h2; omega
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
      dsimp [schedC14]
      have : i + (t + 1) = i + 1 + t := by omega
      rw [this, ht.2]; simp
  have hc_range : 1 ≤ c ∧ c ≤ 7 := by
    have ⟨hpos, hlt⟩ := cwDist_pos_lt (pin s0) (qout s0) (hpq s0)
    simp only [c, minDist]; omega
  -- All-short lift (S = ∅) gives a simple cycle of length `2*N1 + 5*N4 + 7*N6 + (c + 1)`,
  -- which is BOTH even (by bipartiteness) AND `≥ 14` (by girth 14)!
  have hall_short : HasSimpleCycle G.toSimpleGraph (2 * N1.card + 5 * N4.card + 7 * N6.card + (c + 1)) := by
    have h := lift_from_subset_choices G r hr_ge2 cyc hcyc_inj pin qout hpq hmatch ∅
    convert h using 1
    have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]
      omega
    have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
    rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunion,
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj14, hdisj16⟩),
        Finset.sum_union hdisj46]
    have h1 : ∑ s ∈ N1, (if s ∈ (∅ : Finset (Fin r)) then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) = 2 * N1.card := by
      have : ∑ s ∈ N1, (minDist 14 (pin s) (qout s) + 1) = ∑ _s ∈ N1, 2 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h4 : ∑ s ∈ N4, (if s ∈ (∅ : Finset (Fin r)) then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) = 5 * N4.card := by
      have : ∑ s ∈ N4, (minDist 14 (pin s) (qout s) + 1) = ∑ _s ∈ N4, 5 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h6 : ∑ s ∈ N6, (if s ∈ (∅ : Finset (Fin r)) then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) = 7 * N6.card := by
      have : ∑ s ∈ N6, (minDist 14 (pin s) (qout s) + 1) = ∑ _s ∈ N6, 7 := by
        apply Finset.sum_congr rfl; intro s hs
        have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1), (Finset.mem_filter.mp hs).2]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    rw [h1, h4, h6]; simp [c]; ring
  have heven_min := bipartite_cycle_even G.toSimpleGraph hbip _ hall_short
  have hgirth_min := hgirth _ hall_short
  have hN1_lo : (r - 1) / 2 ≤ N1.card := by rw [hN1_card]; exact hN1_win.1
  have hN1_hi : N1.card ≤ (r - 1 + 2 - 1) / 2 := by rw [hN1_card]; exact hN1_win.2
  have hN4_lo : (r - 1) / 4 ≤ N4.card := by rw [hN4_card]; exact hN4_win.1
  have hN4_hi : N4.card ≤ (r - 1 + 4 - 1) / 4 := by rw [hN4_card]; exact hN4_win.2
  have hN6_lo : (r - 1) / 4 ≤ N6.card := by rw [hN6_card]; exact hN6_win.1
  have hN6_hi : N6.card ≤ (r - 1 + 4 - 1) / 4 := by rw [hN6_card]; exact hN6_win.2
  obtain ⟨x, hx, y, hy, z, hz, w, hw, e, he, heq_pow⟩ :=
    bip_c14_schedule_1416_dyadic_all_r N1.card N4.card N6.card c hc_range
      ⟨by omega, by omega, by omega, by omega⟩
      (by omega) heven_min hgirth_min (by intro ⟨a, b, d, e'⟩; exact hnot_r4c7 ⟨by omega, e'⟩)
  obtain ⟨Ax, hAx_sub, hAx_card⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨By, hBy_sub, hBy_card⟩ := Finset.exists_subset_card_eq hy
  obtain ⟨Cz, hCz_sub, hCz_card⟩ := Finset.exists_subset_card_eq hz
  let Dw : Finset (Fin r) := if w = 1 then {s0} else ∅
  let S := Ax ∪ By ∪ Cz ∪ Dw
  have hlift := lift_from_subset_choices G r hr_ge2 cyc hcyc_inj pin qout hpq hmatch S
  apply hno
  refine ⟨e, he, ?_⟩
  convert hlift using 1
  have huniv_eq : (Finset.univ : Finset (Fin r)) = insert s0 ctrl := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, ctrl, Finset.mem_filter, true_and, true_iff, s0, Fin.ext_iff]
    omega
  have hs0_not_ctrl : s0 ∉ ctrl := by simp [ctrl, s0]
  rw [huniv_eq, Finset.sum_insert hs0_not_ctrl, ← hunion,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj14, hdisj16⟩),
      Finset.sum_union hdisj46]
  have hs0_term : (if s0 ∈ S then 14 - minDist 14 (pin s0) (qout s0) + 1 else minDist 14 (pin s0) (qout s0) + 1) =
      (c + 1) + (14 - 2 * c) * w := by
    have hnot1 : s0 ∉ Ax := fun h => hs0_not_ctrl (hunion ▸ Finset.mem_union_left _ (hAx_sub h))
    have hnot4 : s0 ∉ By := fun h => hs0_not_ctrl (hunion ▸ Finset.mem_union_right _ (Finset.mem_union_left _ (hBy_sub h)))
    have hnot6 : s0 ∉ Cz := fun h => hs0_not_ctrl (hunion ▸ Finset.mem_union_right _ (Finset.mem_union_right _ (hCz_sub h)))
    have hw01 : w = 0 ∨ w = 1 := by omega
    rcases hw01 with rfl | rfl <;> simp [S, Dw, hnot1, hnot4, hnot6, c] <;> omega
  have h1_term : ∑ s ∈ N1, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
      2 * N1.card + 12 * x := by
    have h1 : ∑ s ∈ N1, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
        ∑ s ∈ N1, (2 + if s ∈ Ax then 12 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 14 (pin s) (qout s) = 1 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotB : s ∉ By := fun h => Finset.disjoint_left.mp hdisj14 hs (hBy_sub h)
      have hnotC : s ∉ Cz := fun h => Finset.disjoint_left.mp hdisj16 hs (hCz_sub h)
      have hnotD : s ∉ Dw := by
        intro h; simp only [Dw] at h; split_ifs at h
        · simp [s0, Fin.ext_iff] at h; omega
        · simp at h
      by_cases htx : s ∈ Ax <;> simp [S, htx, hnotB, hnotC, hnotD, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAx_sub,
        Finset.sum_const, smul_eq_mul, hAx_card]; ring
  have h4_term : ∑ s ∈ N4, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
      5 * N4.card + 6 * y := by
    have h1 : ∑ s ∈ N4, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
        ∑ s ∈ N4, (5 + if s ∈ By then 6 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 14 (pin s) (qout s) = 4 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotA : s ∉ Ax := fun h => Finset.disjoint_left.mp hdisj14 (hAx_sub h) hs
      have hnotC : s ∉ Cz := fun h => Finset.disjoint_left.mp hdisj46 hs (hCz_sub h)
      have hnotD : s ∉ Dw := by
        intro h; simp only [Dw] at h; split_ifs at h
        · simp [s0, Fin.ext_iff] at h; omega
        · simp at h
      by_cases hty : s ∈ By <;> simp [S, hty, hnotA, hnotC, hnotD, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBy_sub,
        Finset.sum_const, smul_eq_mul, hBy_card]; ring
  have h6_term : ∑ s ∈ N6, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
      7 * N6.card + 2 * z := by
    have h1 : ∑ s ∈ N6, (if s ∈ S then 14 - minDist 14 (pin s) (qout s) + 1 else minDist 14 (pin s) (qout s) + 1) =
        ∑ s ∈ N6, (7 + if s ∈ Cz then 2 else 0) := by
      apply Finset.sum_congr rfl; intro s hs
      have hne0 : s.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hds : minDist 14 (pin s) (qout s) = 6 := by
        simp only [pin, qout, hne0, ↓reduceIte]; rw [hwalk_dist (i + s.1)]; exact (Finset.mem_filter.mp hs).2
      have hnotA : s ∉ Ax := fun h => Finset.disjoint_left.mp hdisj16 (hAx_sub h) hs
      have hnotB : s ∉ By := fun h => Finset.disjoint_left.mp hdisj46 (hBy_sub h) hs
      have hnotD : s ∉ Dw := by
        intro h; simp only [Dw] at h; split_ifs at h
        · simp [s0, Fin.ext_iff] at h; omega
        · simp at h
      by_cases htz : s ∈ Cz <;> simp [S, htz, hnotA, hnotB, hnotD, hds]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hCz_sub,
        Finset.sum_const, smul_eq_mul, hCz_card]; ring
  rw [hs0_term, h1_term, h4_term, h6_term]
  omega

end E64Wave9Agent4
