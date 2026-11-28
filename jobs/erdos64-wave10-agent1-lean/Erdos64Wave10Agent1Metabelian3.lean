import Erdos64Wave10Agent1Core

namespace E64Wave10Agent1

/-! ### Part III: All-Girth Case-2 Inverted-Dihedral & Complete 3-Involution Metabelian Closure -/

/-- Theorem 11 (All-Girth Case-2 Inverted-Dihedral 3-Involution Closure):
    In ANY group `G` (finite or infinite, NOT necessarily metabelian!) with 3 distinct involutions
    `a, b, c ∈ S` satisfying `c * (a * b) * c = a * b`, `Cay(G, S)` ALWAYS has `C_4`, `C_8`, or `C_16`. -/
theorem case2_inverted_dihedral_3inv_all_girths {G : Type*} [Group G] (SG : SymGenSet G)
    {a b c : G} (haS : a ∈ SG.S) (hbS : b ∈ SG.S) (hcS : c ∈ SG.S)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc_comm : c * (a * b) * c = a * b) :
    HasPowerCycle (CayleyGraph SG) := by
  let x : G := a * b
  let y : G := a * c
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hxinv : x⁻¹ = b * a := by show (a * b)⁻¹ = b * a; rw [mul_inv_rev, hainv, hbinv]
  have hyinv : y⁻¹ = c * a := by show (a * c)⁻¹ = c * a; rw [mul_inv_rev, hainv, hcinv]
  have hyxy : y⁻¹ * x * y = x⁻¹ := by
    have h1 : (c * a) * (a * b) * (a * c) = c * b * a * c := by
      calc (c * a) * (a * b) * (a * c) = c * (a * a) * b * a * c := by group
        _ = c * b * a * c := by rw [ha, mul_one]
    have h2 : c * (b * a) * c = b * a := by
      have := congrArg Inv.inv hc_comm
      simp only [mul_inv_rev, hainv, hbinv, hcinv, mul_assoc] at this
      simpa [mul_assoc] using this
    rw [hyinv, hxinv]; simpa [x, y, mul_assoc] using h1.trans h2
  have hyx : y * x = x⁻¹ * y := by
    have h1 : y⁻¹ * x⁻¹ * y = x := by
      calc y⁻¹ * x⁻¹ * y = (y⁻¹ * x * y)⁻¹ := by group
        _ = x := by rw [hyxy, inv_inv]
    calc y * x = y * (y⁻¹ * x⁻¹ * y) := by rw [h1]
      _ = x⁻¹ * y := by group
  have hyix : y⁻¹ * x = x⁻¹ * y⁻¹ := by
    calc y⁻¹ * x = (y⁻¹ * x * y) * y⁻¹ := by group
      _ = x⁻¹ * y⁻¹ := by rw [hyxy]
  have hy2x : (y * y) * x = x * (y * y) := by
    have hyxi : y * x⁻¹ = x * y := by
      calc y * x⁻¹ = y * (x⁻¹ * y⁻¹) * y := by group
        _ = y * (y⁻¹ * x) * y := by rw [← hyix]
        _ = x * y := by group
    calc (y * y) * x = y * (y * x) := by group
      _ = y * (x⁻¹ * y) := by rw [hyx]
      _ = (y * x⁻¹) * y := by group
      _ = x * (y * y) := by rw [hyxi]; group
  let K : Subgroup G := Subgroup.closure ({x, y} : Set G)
  let H : Subgroup G := Subgroup.closure ({x, y * y} : Set G)
  have hHcomm : ∀ u v, u ∈ H → v ∈ H → u * v = v * u := by
    intro u v hu hv
    induction hu using Subgroup.closure_induction with
    | mem p hp =>
      induction hv using Subgroup.closure_induction with
      | mem q hq =>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · rfl
        · exact hy2x.symm
        · exact hy2x
        · rfl
      | one => simp
      | mul q1 q2 _ _ ih1 ih2 => rw [← mul_assoc, ih1, mul_assoc, ih2, ← mul_assoc]
      | inv q _ ih =>
        have h1 := congrArg (fun z => q⁻¹ * z * q⁻¹) ih.symm
        simpa [mul_assoc] using h1
    | one => simp
    | mul p1 p2 _ _ ih1 ih2 => rw [mul_assoc, ih2, ← mul_assoc, ih1, mul_assoc]
    | inv p _ ih =>
      have h1 := congrArg (fun z => p⁻¹ * z * p⁻¹) ih.symm
      simpa [mul_assoc] using h1
  have hHnormK : ∀ g ∈ K, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    have hconj_y : ∀ h ∈ H, y * h * y⁻¹ ∈ H := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem p hp =>
        rcases hp with rfl | rfl
        · have : y * x * y⁻¹ = x⁻¹ := by rw [hyx]; group
          rw [this]; exact H.inv_mem (Subgroup.subset_closure (by simp))
        · have : y * (y * y) * y⁻¹ = y * y := by group
          rw [this]; exact Subgroup.subset_closure (by simp)
      | one => simpa using H.one_mem
      | mul p1 p2 _ _ ih1 ih2 =>
        have : y * (p1 * p2) * y⁻¹ = (y * p1 * y⁻¹) * (y * p2 * y⁻¹) := by group
        rw [this]; exact H.mul_mem ih1 ih2
      | inv p _ ih =>
        have : y * p⁻¹ * y⁻¹ = (y * p * y⁻¹)⁻¹ := by group
        rw [this]; exact H.inv_mem ih
    have hconj_yi : ∀ h ∈ H, y⁻¹ * h * y ∈ H := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem p hp =>
        rcases hp with rfl | rfl
        · rw [hyxy]; exact H.inv_mem (Subgroup.subset_closure (by simp))
        · have : y⁻¹ * (y * y) * y = y * y := by group
          rw [this]; exact Subgroup.subset_closure (by simp)
      | one => simpa using H.one_mem
      | mul p1 p2 _ _ ih1 ih2 =>
        have : y⁻¹ * (p1 * p2) * y = (y⁻¹ * p1 * y) * (y⁻¹ * p2 * y) := by group
        rw [this]; exact H.mul_mem ih1 ih2
      | inv p _ ih =>
        have : y⁻¹ * p⁻¹ * y = (y⁻¹ * p * y)⁻¹ := by group
        rw [this]; exact H.inv_mem ih
    have hconj_all : ∀ u ∈ K, (∀ v ∈ H, u * v * u⁻¹ ∈ H) ∧ (∀ v ∈ H, u⁻¹ * v * u ∈ H) := by
      intro u hu
      induction hu using Subgroup.closure_induction with
      | mem q hq =>
        rcases hq with rfl | rfl
        · constructor
          · intro v hv; exact H.mul_mem (H.mul_mem (Subgroup.subset_closure (by simp)) hv)
              (H.inv_mem (Subgroup.subset_closure (by simp)))
          · intro v hv; exact H.mul_mem (H.mul_mem (H.inv_mem (Subgroup.subset_closure (by simp))) hv)
              (Subgroup.subset_closure (by simp))
        · exact ⟨hconj_y, hconj_yi⟩
      | one => exact ⟨fun v hv => by simpa using hv, fun v hv => by simpa using hv⟩
      | mul u1 u2 _ _ i1 i2 =>
        constructor
        · intro v hv
          have : (u1 * u2) * v * (u1 * u2)⁻¹ = u1 * (u2 * v * u2⁻¹) * u1⁻¹ := by group
          rw [this]; exact i1.1 _ (i2.1 v hv)
        · intro v hv
          have : (u1 * u2)⁻¹ * v * (u1 * u2) = u2⁻¹ * (u1⁻¹ * v * u1) * u2 := by group
          rw [this]; exact i2.2 _ (i1.2 v hv)
      | inv u _ iu => exact ⟨fun v hv => by simpa using iu.2 v hv, fun v hv => by simpa using iu.1 v hv⟩
    exact fun g hg => (hconj_all g hg).1
  have hK_idx2 : ∀ g ∈ K, g ∈ H ∨ g * y⁻¹ ∈ H := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with rfl | rfl
      · left; exact Subgroup.subset_closure (by simp)
      · right; simpa using H.one_mem
    | one => left; exact H.one_mem
    | mul g1 g2 _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · left; exact H.mul_mem h1 h2
      · right; rw [mul_assoc]; exact H.mul_mem h1 h2
      · right
        have : g1 * g2 * y⁻¹ = (g1 * y⁻¹) * (y * g2 * y⁻¹) := by group
        rw [this]; exact H.mul_mem h1 (hHnormK y (Subgroup.subset_closure (by simp)) g2 h2)
      · left
        have : g1 * g2 = (g1 * y⁻¹) * (y * (g2 * y⁻¹) * y⁻¹) * (y * y) := by group
        rw [this]
        exact H.mul_mem (H.mul_mem h1 (hHnormK y (Subgroup.subset_closure (by simp)) _ h2))
          (Subgroup.subset_closure (by simp))
    | inv g _ ih =>
      rcases ih with h1 | h1
      · left; exact H.inv_mem h1
      · right
        have : g⁻¹ * y⁻¹ = (y * (g * y⁻¹)⁻¹ * y⁻¹) * (y * y)⁻¹ := by group
        rw [this]
        exact H.mul_mem (hHnormK y (Subgroup.subset_closure (by simp)) _ (H.inv_mem h1))
          (H.inv_mem (Subgroup.subset_closure (by simp)))
  by_cases haK : a ∈ K
  · have hbK : b ∈ K := by
      have : a * x = b := by simp only [x]; rw [← mul_assoc, ha, one_mul]
      rw [← this]; exact K.mul_mem haK (Subgroup.subset_closure (by simp))
    rcases hK_idx2 a haK with haH | haH'
    · have hb_a_b : b * a * b ∈ H := by have := hHnormK b hbK a haH; rwa [hbinv] at this
      have hcomm_a : a * (b * a * b) = (b * a * b) * a := hHcomm _ _ haH hb_a_b
      have h4 : (a * b) ^ 4 = 1 := by
        have h1 : (a * b) ^ 4 = (a * (b * a * b)) * (a * b * a * b) := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]; group
        rw [h1, hcomm_a]
        calc (b * a * b) * a * (a * b * a * b)
            = b * a * b * (a * a) * b * a * b := by group
          _ = b * a * (b * b) * a * b := by rw [ha, mul_one]; group
          _ = b * (a * a) * b := by rw [hb, mul_one]; group
          _ = 1 := by rw [ha, mul_one]; exact hb
      exact involution_order4_c4_or_c8 SG haS hbS ha hb hab h4
    · have hcH : c ∈ H := by
        have : c = (a * y⁻¹) * (y * y) := by
          calc c = a * y := by simp only [y]; rw [← mul_assoc, ha, one_mul]
            _ = (a * y⁻¹) * (y * y) := by group
        rw [this]; exact H.mul_mem haH' (Subgroup.subset_closure (by simp))
      have ha_c_a : a * c * a ∈ H := by have := hHnormK a haK c hcH; rwa [hainv] at this
      have hcomm_c : c * (a * c * a) = (a * c * a) * c := hHcomm _ _ hcH ha_c_a
      have h4 : (a * c) ^ 4 = 1 := by
        have h1 : (a * c) ^ 4 = a * (c * (a * c * a)) * (c * a * c) := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]; group
        rw [h1, hcomm_c]
        calc a * ((a * c * a) * c) * (c * a * c)
            = (a * a) * c * a * (c * c) * a * c := by group
          _ = c * a * a * c := by rw [ha, hc, one_mul, mul_one]
          _ = c * (a * a) * c := by rw [mul_assoc c a a]
          _ = 1 := by rw [ha, mul_one]; exact hc
      exact involution_order4_c4_or_c8 SG haS hcS ha hc hac h4
  · have hdisj_K : ∀ u v : G, u ∈ K → v ∈ K → u ≠ v * a := fun u v hu hv hEq => by
      have : a ∈ K := by
        have : v⁻¹ * u = a := by rw [hEq, inv_mul_cancel_left]
        rw [← this]; exact K.mul_mem (K.inv_mem hv) hu
      exact haK this
    have hx1 : x ≠ 1 := fun h => hab (by
      have := eq_inv_of_mul_eq_one_right h; rw [hainv] at this; exact this.symm)
    by_cases hx4 : x ^ 4 = 1
    · exact involution_order4_c4_or_c8 SG haS hbS ha hb hab hx4
    · by_cases hy2 : y ^ 2 = 1
      · have hy4 : y ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hy2, mul_one]
        exact involution_order4_c4_or_c8 SG haS hcS ha hc hac hy4
      · have hx2 : x * x ≠ 1 := fun h => hx4 (by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, h, mul_one])
        have hy_sq : y * y ≠ 1 := fun h => hy2 (by rwa [sq])
        have hodd_y : ∀ (i : ℤ) (j : ℤ), j % 2 = 1 → x ^ i * y ^ j ≠ 1 := by
          intro i j hj hEq
          have hyj_comm : y ^ j * x * (y ^ j)⁻¹ = x⁻¹ := by
            have hdiv := Int.ediv_add_emod j 2; rw [hj] at hdiv
            have h1 : y ^ j = (y * y) ^ (j / 2) * y := by
              calc y ^ j = y ^ (2 * (j / 2) + 1) := by rw [hdiv]
                _ = y ^ (2 * (j / 2)) * y := by rw [zpow_add_one]
                _ = (y ^ (2 : ℤ)) ^ (j / 2) * y := by rw [zpow_mul]
                _ = (y * y) ^ (j / 2) * y := by rw [zpow_two, sq]
            rw [h1, mul_inv_rev]
            calc (y * y) ^ (j / 2) * y * x * (y⁻¹ * ((y * y) ^ (j / 2))⁻¹)
                = (y * y) ^ (j / 2) * (y * x * y⁻¹) * ((y * y) ^ (j / 2))⁻¹ := by group
              _ = (y * y) ^ (j / 2) * x⁻¹ * ((y * y) ^ (j / 2))⁻¹ := by
                  have : y * x * y⁻¹ = x⁻¹ := by rw [hyx]; group
                  rw [this]
              _ = x⁻¹ := by
                  have hcom := hHcomm ((y * y) ^ (j / 2)) x⁻¹
                    (H.zpow_mem (Subgroup.subset_closure (by simp)) (j / 2))
                    (H.inv_mem (Subgroup.subset_closure (by simp)))
                  rw [hcom]; group
          have hyj_eq : y ^ j = x ^ (-i) := by
            have := eq_inv_of_mul_eq_one_right hEq; simpa [zpow_neg] using this
          rw [hyj_eq] at hyj_comm
          have hx_eq_xi : x = x⁻¹ := by
            calc x = x ^ (-i) * x * (x ^ (-i))⁻¹ := by group
              _ = x⁻¹ := hyj_comm
          exact hx2 (by calc x * x = x * x⁻¹ := by rw [← hx_eq_xi]
            _ = 1 := mul_inv_cancel x)
        have heven_y2 : ∀ (i : ℤ) (s : ℤ), (s = 2 ∨ s = -2) → x ^ i * y ^ s = 1 → x ^ (2 * i) = 1 := by
          intro i s hs hEq
          have hconj : y * (x ^ i * y ^ s) * y⁻¹ = 1 := by rw [hEq, mul_one, mul_inv_cancel]
          have hyxi : y * x ^ i * y⁻¹ = x ^ (-i) := by
            have h1 : y * x * y⁻¹ = x⁻¹ := by rw [hyx]; group
            calc y * x ^ i * y⁻¹ = (y * x * y⁻¹) ^ i := by rw [conj_zpow]
              _ = (x⁻¹) ^ i := by rw [h1]
              _ = x ^ (-i) := by rw [inv_zpow, zpow_neg]
          have h2 : x ^ (-i) * y ^ s = 1 := by
            calc x ^ (-i) * y ^ s = (y * x ^ i * y⁻¹) * (y * y ^ s * y⁻¹) := by
                   rw [hyxi]; congr 1
                   rcases hs with rfl | rfl <;> simp [zpow_two, zpow_neg, sq] <;> group
              _ = y * (x ^ i * y ^ s) * y⁻¹ := by group
              _ = 1 := hconj
          have h3 : x ^ i = x ^ (-i) := by
            calc x ^ i = (x ^ i * y ^ s) * (y ^ s)⁻¹ := by group
              _ = (x ^ (-i) * y ^ s) * (y ^ s)⁻¹ := by rw [hEq, h2]
              _ = x ^ (-i) := by group
          calc x ^ (2 * i) = x ^ i * x ^ i := by rw [two_mul, zpow_add]
            _ = x ^ i * x ^ (-i) := by rw [← h3]
            _ = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
        by_cases hx3 : x * x * x = 1
        · let W8 : List G := [a, b, a, b, c, a, b, c]
          have hW8prod : W8.prod = 1 := by
            show a * (b * (a * (b * (c * (a * (b * (c * 1))))))) = 1
            calc a * (b * (a * (b * (c * (a * (b * (c * 1)))))))
                = (a * b) * (a * b) * (c * (a * b) * c) := by group
              _ = x * x * x := by rw [hc_comm]
              _ = 1 := hx3
          obtain ⟨C, hClen⟩ := cayley_cycle_of_word SG W8 (by simp [W8])
            (fun i hi => by have : i < 8 := hi; interval_cases i <;> assumption) hW8prod
            (fun i j hij hj hcoll => by
              have hc_eq : c = y⁻¹ * a := by rw [hyinv, mul_assoc, ha, mul_one]
              have hx_mem : x ∈ K := Subgroup.subset_closure (by simp)
              have hy_mem : y ∈ K := Subgroup.subset_closure (by simp)
              have hp5 : a * (b * (a * (b * c))) = x * x * y⁻¹ * a := by
                rw [hc_eq]; simp only [x]; group
              have hp6 : a * (b * (a * (b * (c * a)))) = x * x * y⁻¹ := by
                calc a * (b * (a * (b * (c * a)))) = (a * (b * (a * (b * c)))) * a := by group
                  _ = x * x * y⁻¹ * (a * a) := by rw [hp5]; group
                  _ = x * x * y⁻¹ := by rw [ha, mul_one]
              have hp7 : a * (b * (a * (b * (c * (a * b))))) = y⁻¹ * a := by
                have hcx : c * x = x * c := by
                  calc c * x = (c * x * c) * c := by rw [mul_assoc, hc, mul_one]
                    _ = x * c := by rw [hc_comm]
                calc a * (b * (a * (b * (c * (a * b)))))
                    = x * x * (c * x) := by simp only [x]; group
                  _ = (x * x * x) * c := by rw [hcx]; group
                  _ = y⁻¹ * a := by rw [hx3, one_mul, hc_eq]
              have hj8 : j < 8 := by simpa [W8] using hj
              have hi8 : i < 8 := by omega
              interval_cases i <;> interval_cases j <;>
                simp only [W8, List.take, List.prod_cons, List.prod_nil, mul_one] at hcoll
              all_goals
                try rw [hp5] at hcoll
                try rw [hp6] at hcoll
                try rw [hp7] at hcoll
                first
                | exact hdisj_K _ _ K.one_mem K.one_mem (by simpa using hcoll)
                | exact hdisj_K _ _ K.one_mem hx_mem (by simpa [x, mul_assoc] using hcoll)
                | exact hdisj_K _ _ K.one_mem (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) hcoll
                | exact hdisj_K _ _ K.one_mem (K.inv_mem hy_mem) hcoll
                | exact hdisj_K _ _ hx_mem K.one_mem (by simpa [x, mul_assoc] using hcoll.symm)
                | exact hdisj_K _ _ hx_mem hx_mem (by simpa [x, mul_assoc] using hcoll)
                | exact hdisj_K _ _ hx_mem (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) (by simpa [x, mul_assoc] using hcoll)
                | exact hdisj_K _ _ hx_mem (K.inv_mem hy_mem) (by simpa [x, mul_assoc] using hcoll)
                | exact hdisj_K _ _ (K.mul_mem hx_mem hx_mem) K.one_mem (by simpa [x, mul_assoc] using hcoll.symm)
                | exact hdisj_K _ _ (K.mul_mem hx_mem hx_mem) hx_mem (by simpa [x, mul_assoc] using hcoll.symm)
                | exact hdisj_K _ _ (K.mul_mem hx_mem hx_mem) (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) (by simpa [x, mul_assoc] using hcoll)
                | exact hdisj_K _ _ (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem) (by simpa [x, mul_assoc] using hcoll)
                | exact hdisj_K _ _ (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) K.one_mem (by simpa [x, mul_assoc] using hcoll.symm)
                | exact hdisj_K _ _ (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) hx_mem (by simpa [x, mul_assoc] using hcoll.symm)
                | exact hdisj_K _ _ (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) hcoll.symm
                | exact hdisj_K _ _ (K.mul_mem (K.mul_mem hx_mem hx_mem) (K.inv_mem hy_mem)) (K.inv_mem hy_mem) hcoll
                | exact hx1 (by simpa [x] using hcoll.symm)
                | exact hx2 (by simpa [x, mul_assoc] using hcoll.symm)
                | exact hodd_y 2 (-1) (by omega) (by simpa [zpow_two, sq] using hcoll.symm)
                | exact hx1 (mul_right_cancel (b := a) (by simpa [x, mul_assoc] using hcoll.symm))
                | exact hodd_y 2 (-1) (by omega) (by
                    have := mul_right_cancel (b := a) (by simpa using hcoll.symm : x * x * y⁻¹ * a = 1 * a)
                    simpa [zpow_two, sq] using this)
                | exact hodd_y 0 (-1) (by omega) (by
                    have := mul_right_cancel (b := a) (by simpa using hcoll.symm : y⁻¹ * a = 1 * a)
                    simpa using this)
                | exact hx1 (mul_left_cancel (a := x) (by simpa [x, mul_assoc] using hcoll.symm))
                | exact hodd_y 1 (-1) (by omega) (by
                    have : x * (x * y⁻¹) = x * 1 := by simpa [x, mul_assoc] using hcoll.symm
                    simpa using mul_left_cancel this)
                | exact hodd_y 1 (-1) (by omega) (by
                    have h1 : x * a = x * x * y⁻¹ * a := by simpa [x, mul_assoc] using hcoll
                    have h2 : x = x * (x * y⁻¹) := by simpa [mul_assoc] using mul_right_cancel h1
                    simpa using (mul_left_cancel (a := x) (by simpa using h2.symm)))
                | exact hodd_y (-1) (-1) (by omega) (by
                    have h1 : x * a = y⁻¹ * a := by simpa [x, mul_assoc] using hcoll
                    have h2 : x = y⁻¹ := mul_right_cancel h1
                    have : x⁻¹ * y⁻¹ = 1 := by rw [← h2, inv_mul_cancel]
                    simpa using this)
                | exact hodd_y 0 (-1) (by omega) (by
                    have h1 : x * x = x * x * y⁻¹ := by simpa [x, mul_assoc] using hcoll
                    simpa using (mul_left_cancel (a := x * x) (by simpa using h1.symm)))
                | exact hx2 (by
                    have h1 : x * x * y⁻¹ = y⁻¹ := mul_right_cancel hcoll
                    exact mul_right_cancel (b := y⁻¹) (by simpa using h1)))
          exact ⟨C, 3, by omega, by simpa [W8] using hClen⟩
        · have hx_mem : x ∈ K := Subgroup.subset_closure (by simp)
          have hy_mem : y ∈ K := Subgroup.subset_closure (by simp)
          let fK : ℤ × ℤ → G := fun p => x ^ p.1 * y ^ p.2
          have hfK_mem : ∀ p : ℤ × ℤ, fK p ∈ K := fun p =>
            K.mul_mem (K.zpow_mem hx_mem p.1) (K.zpow_mem hy_mem p.2)
          have hfK_eq : ∀ p q : ℤ × ℤ, fK p = fK q → x ^ (p.1 - q.1) * y ^ (p.2 - q.2) = 1 := by
            intro ⟨i1, j1⟩ ⟨i2, j2⟩ hEq
            have h1 : x ^ (-i2) * (x ^ i1 * y ^ j1) * y ^ (-j2) = x ^ (-i2) * (x ^ i2 * y ^ j2) * y ^ (-j2) := by
              simp only [fK] at hEq; rw [hEq]
            have hLHS : x ^ (-i2) * (x ^ i1 * y ^ j1) * y ^ (-j2) = x ^ (i1 - i2) * y ^ (j1 - j2) := by
              calc x ^ (-i2) * (x ^ i1 * y ^ j1) * y ^ (-j2)
                  = (x ^ (-i2) * x ^ i1) * (y ^ j1 * y ^ (-j2)) := by group
                _ = x ^ (-i2 + i1) * y ^ (j1 + -j2) := by rw [← zpow_add, ← zpow_add]
                _ = x ^ (i1 - i2) * y ^ (j1 - j2) := by congr 2 <;> omega
            have hRHS : x ^ (-i2) * (x ^ i2 * y ^ j2) * y ^ (-j2) = 1 := by
              calc x ^ (-i2) * (x ^ i2 * y ^ j2) * y ^ (-j2)
                  = (x ^ (-i2) * x ^ i2) * (y ^ j2 * y ^ (-j2)) := by group
                _ = 1 := by simp
            rw [hLHS, hRHS] at h1; exact h1
          have hfK_ne : ∀ p q : ℤ × ℤ, p ≠ q →
              (-3 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 3) → (-2 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 2) →
              ((p.2 - q.2 = 2 ∨ p.2 - q.2 = -2) → (-2 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 2)) →
              fK p ≠ fK q := by
            intro ⟨i1, j1⟩ ⟨i2, j2⟩ hne hi hj hij2 hEq
            have h1 := hfK_eq (i1, j1) (i2, j2) hEq
            have hd2 : j1 - j2 = -2 ∨ j1 - j2 = -1 ∨ j1 - j2 = 0 ∨ j1 - j2 = 1 ∨ j1 - j2 = 2 := by omega
            rcases hd2 with h | h | h | h | h
            · have hi2 := hij2 (Or.inr h)
              have h2i := heven_y2 (i1 - i2) (j1 - j2) (Or.inr h) h1
              have hcases : i1 - i2 = -2 ∨ i1 - i2 = -1 ∨ i1 - i2 = 0 ∨ i1 - i2 = 1 ∨ i1 - i2 = 2 := by omega
              rcases hcases with hi' | hi' | hi' | hi' | hi'
              · exact hx4 (by rw [hi'] at h2i; simpa using inv_eq_one.mp (by simpa [show (2 * (-2) : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
              · exact hx2 (by rw [hi'] at h2i; simpa [sq] using inv_eq_one.mp (by simpa [show (2 * (-1) : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
              · exact hy_sq (by rw [hi', h] at h1; simpa [sq] using inv_eq_one.mp (by simpa [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h1))
              · exact hx2 (by rw [hi'] at h2i; simpa [zpow_two, sq] using h2i)
              · exact hx4 (by rw [hi'] at h2i; simpa [show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by rfl] using h2i)
            · exact hodd_y (i1 - i2) (j1 - j2) (by omega) h1
            · rw [h, zpow_zero, mul_one] at h1
              have hne_i : i1 - i2 ≠ 0 := fun hi0 => hne (Prod.ext (by omega) (by omega))
              have hcases : i1 - i2 = -3 ∨ i1 - i2 = -2 ∨ i1 - i2 = -1 ∨ i1 - i2 = 1 ∨ i1 - i2 = 2 ∨ i1 - i2 = 3 := by omega
              rcases hcases with hi' | hi' | hi' | hi' | hi' | hi'
              · exact hx3 (by rw [hi'] at h1; have := inv_eq_one.mp (by simpa [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg] using h1); simpa [pow_succ, sq] using this)
              · exact hx2 (by rw [hi'] at h1; have := inv_eq_one.mp (by simpa [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h1); simpa [sq] using this)
              · exact hx1 (by rw [hi'] at h1; simpa using h1)
              · exact hx1 (by rw [hi'] at h1; simpa using h1)
              · exact hx2 (by rw [hi'] at h1; simpa [zpow_two, sq] using h1)
              · exact hx3 (by rw [hi'] at h1; simpa [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, pow_succ, sq] using h1)
            · exact hodd_y (i1 - i2) (j1 - j2) (by omega) h1
            · have hi2 := hij2 (Or.inl h)
              have h2i := heven_y2 (i1 - i2) (j1 - j2) (Or.inl h) h1
              have hcases : i1 - i2 = -2 ∨ i1 - i2 = -1 ∨ i1 - i2 = 0 ∨ i1 - i2 = 1 ∨ i1 - i2 = 2 := by omega
              rcases hcases with hi' | hi' | hi' | hi' | hi'
              · exact hx4 (by rw [hi'] at h2i; simpa using inv_eq_one.mp (by simpa [show (2 * (-2) : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
              · exact hx2 (by rw [hi'] at h2i; simpa [sq] using inv_eq_one.mp (by simpa [show (2 * (-1) : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
              · exact hy_sq (by rw [hi', h] at h1; simpa [zpow_two, sq] using h1)
              · exact hx2 (by rw [hi'] at h2i; simpa [zpow_two, sq] using h2i)
              · exact hx4 (by rw [hi'] at h2i; simpa [show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by rfl] using h2i)
          let L16 : List G := [
            fK (0,0), fK (0,0) * a, fK (1,0), fK (1,0) * a,
            fK (2,0), fK (2,0) * a, fK (3,0), fK (3,-1) * a,
            fK (2,-1), fK (2,-1) * a, fK (1,-1), fK (1,-2) * a,
            fK (1,-2), fK (0,-2) * a, fK (0,-1), fK (0,-1) * a
          ]
          have hnd16 : L16.Nodup := by
            have hpair : ∀ (i j : ℕ) (hij : i < j) (hj : j < 16), L16[i]'(by simp [L16]; omega) ≠ L16[j]'(by simp [L16]; omega) := by
              intro i j hij hj
              have hi : i < 16 := by omega
              interval_cases i <;> interval_cases j <;> simp only [L16, List.getElem_cons_zero, List.getElem_cons_succ]
              all_goals
                first
                | exact hdisj_K _ _ (hfK_mem _) (hfK_mem _)
                | exact fun h => hdisj_K _ _ (hfK_mem _) (hfK_mem _) h.symm
                | (apply hfK_ne; decide; omega; omega; intro _; omega)
                | (intro h; exact hfK_ne _ _ (by decide) (by omega) (by omega) (by intro _; omega) (mul_right_cancel h))
            rw [List.nodup_iff_injective_getElem]
            intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
            simp only [Fin.mk.injEq]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hpair i j hlt (by simpa [L16] using hj) hEq
            · exact hpair j i hgt (by simpa [L16] using hi) hEq.symm
          have adj_a_fwd : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fK p) (fK p * a) := fun p => by
            show (fK p)⁻¹ * (fK p * a) ∈ SG.S; simpa using haS
          have adj_a_bwd : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fK p * a) (fK p) := fun p =>
            cayley_adj_symm (adj_a_fwd p)
          have hc_eq : c = y⁻¹ * a := by rw [hyinv, mul_assoc, ha, mul_one]
          have adj_b_bwd_even : ∀ i j : ℤ, j % 2 = 0 →
              (CayleyGraph SG).Adj (fK (i, j) * a) (fK (i + 1, j)) := fun i j hj => by
            show (fK (i, j) * a)⁻¹ * fK (i + 1, j) ∈ SG.S
            have hyj_x : y ^ j * x = x * y ^ j := by
              have hdiv := Int.ediv_add_emod j 2; rw [hj, add_zero] at hdiv
              have : y ^ j = (y * y) ^ (j / 2) := by
                calc y ^ j = y ^ (2 * (j / 2)) := by rw [hdiv]
                  _ = (y ^ (2 : ℤ)) ^ (j / 2) := zpow_mul y 2 (j / 2)
                  _ = (y * y) ^ (j / 2) := by rw [zpow_two, sq]
              rw [this]; exact hHcomm _ _ (H.zpow_mem (Subgroup.subset_closure (by simp)) (j / 2))
                (Subgroup.subset_closure (by simp))
            have hstep : fK (i, j) * a * b = fK (i + 1, j) := by
              simp only [fK]
              calc x ^ i * y ^ j * a * b = x ^ i * y ^ j * x := by simp only [x]; group
                _ = x ^ i * (x * y ^ j) := by rw [mul_assoc, hyj_x]
                _ = x ^ (i + 1) * y ^ j := by rw [← mul_assoc, ← zpow_add_one]
            rw [← hstep, mul_inv_rev, hainv]
            have : a * (fK (i, j))⁻¹ * (fK (i, j) * a * b) = b := by
              calc a * (fK (i, j))⁻¹ * (fK (i, j) * a * b) = (a * a) * b := by group
                _ = b := by rw [ha, one_mul]
            rw [this]; exact hbS
          have adj_b_bwd_odd : ∀ i j : ℤ, j % 2 = 1 →
              (CayleyGraph SG).Adj (fK (i, j) * a) (fK (i - 1, j)) := fun i j hj => by
            show (fK (i, j) * a)⁻¹ * fK (i - 1, j) ∈ SG.S
            have hyj_x : y ^ j * x = x⁻¹ * y ^ j := by
              have hdiv := Int.ediv_add_emod j 2; rw [hj] at hdiv
              have h1 : y ^ j = (y * y) ^ (j / 2) * y := by
                calc y ^ j = y ^ (2 * (j / 2) + 1) := by rw [hdiv]
                  _ = (y ^ (2 : ℤ)) ^ (j / 2) * y := by rw [zpow_add_one, zpow_mul]
                  _ = (y * y) ^ (j / 2) * y := by rw [zpow_two, sq]
              rw [h1, mul_assoc, hyx, ← mul_assoc]
              have hcom := hHcomm ((y * y) ^ (j / 2)) x⁻¹
                (H.zpow_mem (Subgroup.subset_closure (by simp)) (j / 2))
                (H.inv_mem (Subgroup.subset_closure (by simp)))
              rw [hcom, mul_assoc]
            have hstep : fK (i, j) * a * b = fK (i - 1, j) := by
              simp only [fK]
              calc x ^ i * y ^ j * a * b = x ^ i * (y ^ j * x) := by simp only [x]; group
                _ = x ^ i * (x⁻¹ * y ^ j) := by rw [hyj_x]
                _ = x ^ (i - 1) * y ^ j := by rw [← mul_assoc, ← zpow_sub_one]
            rw [← hstep, mul_inv_rev, hainv]
            have : a * (fK (i, j))⁻¹ * (fK (i, j) * a * b) = b := by
              calc a * (fK (i, j))⁻¹ * (fK (i, j) * a * b) = (a * a) * b := by group
                _ = b := by rw [ha, one_mul]
            rw [this]; exact hbS
          have adj_b_fwd_even : ∀ i j : ℤ, j % 2 = 0 →
              (CayleyGraph SG).Adj (fK (i, j)) (fK (i - 1, j) * a) := fun i j hj =>
            cayley_adj_symm (by simpa [sub_add_cancel] using adj_b_bwd_even (i - 1) j hj)
          have adj_c_fwd : ∀ i j : ℤ, (CayleyGraph SG).Adj (fK (i, j)) (fK (i, j - 1) * a) := fun i j => by
            show (fK (i, j))⁻¹ * (fK (i, j - 1) * a) ∈ SG.S
            have hstep : fK (i, j) * c = fK (i, j - 1) * a := by
              simp only [fK]; rw [hc_eq, ← mul_assoc, mul_assoc (x ^ i), ← zpow_sub_one]
            rw [← hstep, inv_mul_cancel_left]; exact hcS
          have adj_c_bwd : ∀ i j : ℤ, (CayleyGraph SG).Adj (fK (i, j) * a) (fK (i, j + 1)) := fun i j => by
            show (fK (i, j) * a)⁻¹ * fK (i, j + 1) ∈ SG.S
            have hstep : fK (i, j) * a * c = fK (i, j + 1) := by
              simp only [fK]; rw [mul_assoc, mul_assoc, ← mul_assoc a c, show a * c = y from rfl, ← mul_assoc, mul_assoc (x ^ i), ← zpow_add_one]
            rw [← hstep, mul_inv_rev, hainv]
            have : a * (fK (i, j))⁻¹ * (fK (i, j) * a * c) = c := by
              calc a * (fK (i, j))⁻¹ * (fK (i, j) * a * c) = (a * a) * c := by group
                _ = c := by rw [ha, one_mul]
            rw [this]; exact hcS
          have hch16 : L16.IsChain (CayleyGraph SG).Adj := by
            simp only [L16, List.isChain_cons_cons, List.isChain_singleton, and_true]
            refine ⟨adj_a_fwd _, adj_b_bwd_even 0 0 (by omega),
              adj_a_fwd _, adj_b_bwd_even 1 0 (by omega),
              adj_a_fwd _, adj_b_bwd_even 2 0 (by omega),
              adj_c_fwd 3 0, adj_b_bwd_odd 3 (-1) (by omega),
              adj_a_fwd _, adj_b_bwd_odd 2 (-1) (by omega),
              adj_c_fwd 1 (-1), adj_a_bwd _,
              adj_b_fwd_even 1 (-2) (by omega), adj_c_bwd 0 (-2),
              adj_a_fwd _⟩
          have hwrap16 : (CayleyGraph SG).Adj (L16.getLast (by simp [L16])) (L16.head (by simp [L16])) := by
            simp only [L16, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
            exact adj_c_bwd 0 (-1)
          exact ⟨SimpleCycle.ofList L16 (by simp [L16]) hnd16 hch16 (by simp [L16]) hwrap16,
            4, by omega, by simp [SimpleCycle.ofList, L16]⟩

private lemma metabelian_W16_prod_eq_one {G : Type*} [Group G] (hM : IsMetabelian G)
    {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    ([a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c] : List G).prod = 1 := by
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hg : a * b * a * b ∈ derivedSubgroup G := by
    have h := comm_mem_derived a b; rwa [hainv, hbinv] at h
  have hh : c * a * b * c * b * a ∈ derivedSubgroup G := by
    have h := comm_mem_derived c (a * b)
    rw [hcinv, mul_inv_rev, hainv, hbinv] at h; simpa [mul_assoc] using h
  have hcomm : (a * b * a * b) * (c * a * b * c * b * a) =
               (c * a * b * c * b * a) * (a * b * a * b) := hM _ _ hg hh
  have hbaab : b * a * (a * b) = 1 := by
    calc b * a * (a * b) = b * (a * a) * b := by group
      _ = 1 := by rw [ha, mul_one]; exact hb
  have hcomm2 : (a * b * a * b) * (c * a * b * c) = (c * a * b * c) * (a * b * a * b) := by
    have h1 := congrArg (· * (a * b)) hcomm
    have hcomm_ab : (a * b * a * b) * (a * b) = (a * b) * (a * b * a * b) := by group
    have hLHS : (a * b * a * b) * (c * a * b * c * b * a) * (a * b) =
                (a * b * a * b) * (c * a * b * c) := by
      calc (a * b * a * b) * (c * a * b * c * b * a) * (a * b)
          = (a * b * a * b) * (c * a * b * c) * (b * a * (a * b)) := by group
        _ = (a * b * a * b) * (c * a * b * c) := by rw [hbaab, mul_one]
    have hRHS : (c * a * b * c * b * a) * (a * b * a * b) * (a * b) =
                (c * a * b * c) * (a * b * a * b) := by
      calc (c * a * b * c * b * a) * (a * b * a * b) * (a * b)
          = (c * a * b * c * b * a) * ((a * b) * (a * b * a * b)) := by rw [mul_assoc, hcomm_ab]
        _ = (c * a * b * c) * (b * a * (a * b)) * (a * b * a * b) := by group
        _ = (c * a * b * c) * (a * b * a * b) := by rw [hbaab, mul_one]
    rw [hLHS, hRHS] at h1; exact h1
  have hab_inv : (a * b * a * b) * (b * a * b * a) = 1 := by
    calc (a * b * a * b) * (b * a * b * a)
        = a * b * a * (b * b) * a * b * a := by group
      _ = a * b * (a * a) * b * a := by rw [hb, mul_one]; group
      _ = a * (b * b) * a := by rw [ha, mul_one]; group
      _ = 1 := by rw [hb, mul_one]; exact ha
  have hcabc_inv : (c * a * b * c) * (c * b * a * c) = 1 := by
    calc (c * a * b * c) * (c * b * a * c)
        = c * a * b * (c * c) * b * a * c := by group
      _ = c * a * (b * b) * a * c := by rw [hc, mul_one]; group
      _ = c * (a * a) * c := by rw [hb, mul_one]; group
      _ = 1 := by rw [ha, mul_one]; exact hc
  show a * (b * (a * (b * (c * (a * (b * (c * (b * (a * (b * (a * (c * (b * (a * (c * 1))))))))))))))) = 1
  calc a * (b * (a * (b * (c * (a * (b * (c * (b * (a * (b * (a * (c * (b * (a * (c * 1)))))))))))))))
      = ((a * b * a * b) * (c * a * b * c)) * (b * a * b * a) * (c * b * a * c) := by group
    _ = ((c * a * b * c) * (a * b * a * b)) * (b * a * b * a) * (c * b * a * c) := by rw [hcomm2]
    _ = (c * a * b * c) * ((a * b * a * b) * (b * a * b * a)) * (c * b * a * c) := by group
    _ = (c * a * b * c) * (c * b * a * c) := by rw [hab_inv, mul_one]
    _ = 1 := hcabc_inv

/-- Core helper for Theorem 12: Closes any 3-involution metabelian triple whenever
    `a, b, c, a*c, b*c ∉ derivedSubgroup G`. -/
private lemma metabelian_3inv_core {G : Type*} [Group G]
    (hM : IsMetabelian G) (SG : SymGenSet G) {a b c : G}
    (haS : a ∈ SG.S) (hbS : b ∈ SG.S) (hcS : c ∈ SG.S)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haA : a ∉ derivedSubgroup G) (hbA : b ∉ derivedSubgroup G) (hcA : c ∉ derivedSubgroup G)
    (hacA : a * c ∉ derivedSubgroup G) (hbcA : b * c ∉ derivedSubgroup G) :
    HasPowerCycle (CayleyGraph SG) := by
  let A := derivedSubgroup G
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hab_ne1 : a * b ≠ 1 := fun h => hab (by
    have := eq_inv_of_mul_eq_one_right h; rw [hainv] at this; exact this.symm)
  have hba_ne1 : b * a ≠ 1 := fun h => hab (by
    have := eq_inv_of_mul_eq_one_left h; rw [hainv] at this; exact this.symm)
  have close_rel :
      (a * b * a * b = 1 ∨ c * (a * b) * c = a * b ∨ c * (a * b) * c = b * a ∨
       a * c = c * a ∨ a * b * c = 1) → HasPowerCycle (CayleyGraph SG) := by
    intro hrel
    rcases hrel with h4 | hc2 | hgd | hcom | habc
    · exact involution_comm_c4 SG haS hbS ha hb hab (by
        have h1 : (a * b) * (a * b) = 1 := by simpa [mul_assoc] using h4
        calc a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
          _ = b * a := by rw [mul_inv_rev, hainv, hbinv])
    · exact case2_inverted_dihedral_3inv_all_girths SG haS hbS hcS ha hb hc hab hac hbc hc2
    · apply generalized_dihedral_3inv_all_girths SG haS hbS hcS ha hb hc hab hac hbc
      have h1 : a * c * (a * b) * c = a * (b * a) := by
        calc a * c * (a * b) * c = a * (c * (a * b) * c) := by group
          _ = a * (b * a) := by rw [hgd]
      calc (a * b) * (a * c) = (a * (b * a)) * c := by group
        _ = (a * c * (a * b) * c) * c := by rw [← h1]
        _ = (a * c) * (a * b) * (c * c) := by group
        _ = (a * c) * (a * b) := by rw [hc, mul_one]
    · exact involution_comm_c4 SG haS hcS ha hc hac hcom
    · exact involution_comm_c4 SG haS hbS ha hb hab (by
        have h1 : a * b = c := by
          have := eq_inv_of_mul_eq_one_left habc; rwa [hcinv] at this
        calc a * b = c := h1
          _ = c⁻¹ := hcinv.symm
          _ = (a * b)⁻¹ := by rw [← h1]
          _ = b * a := by rw [mul_inv_rev, hainv, hbinv])
  have hcub_comm : (c = (a * b) * (a * b) * (a * b) ∨ c = (b * a) * (b * a) * (b * a)) → a * c = c * a := by
    intro h
    rcases h with hEq | hEq
    · have hinv : ((a * b) * (a * b) * (a * b))⁻¹ = (a * b) * (a * b) * (a * b) := by rw [← hEq]; exact hcinv
      have h1 : a * ((a * b) * (a * b) * (a * b)) * a = (b * a) * (b * a) * (b * a) := by
        calc a * ((a * b) * (a * b) * (a * b)) * a
            = (a * a) * b * a * b * a * b * a := by group
          _ = (b * a) * (b * a) * (b * a) := by rw [ha, one_mul]; group
      have h2 : (b * a) * (b * a) * (b * a) = ((a * b) * (a * b) * (a * b))⁻¹ := by
        simp only [mul_inv_rev, hainv, hbinv, mul_assoc]
      rw [hEq]
      calc a * ((a * b) * (a * b) * (a * b))
          = (a * ((a * b) * (a * b) * (a * b)) * a) * a := by rw [mul_assoc, ha, mul_one]
        _ = ((a * b) * (a * b) * (a * b)) * a := by rw [h1, h2, hinv]
    · have hinv : ((b * a) * (b * a) * (b * a))⁻¹ = (b * a) * (b * a) * (b * a) := by rw [← hEq]; exact hcinv
      have h1 : a * ((b * a) * (b * a) * (b * a)) * a = (a * b) * (a * b) * (a * b) := by
        calc a * ((b * a) * (b * a) * (b * a)) * a
            = a * b * a * b * a * b * (a * a) := by group
          _ = (a * b) * (a * b) * (a * b) := by rw [ha, mul_one]; group
      have h2 : (a * b) * (a * b) * (a * b) = ((b * a) * (b * a) * (b * a))⁻¹ := by
        simp only [mul_inv_rev, hainv, hbinv, mul_assoc]
      rw [hEq]
      calc a * ((b * a) * (b * a) * (b * a))
          = (a * ((b * a) * (b * a) * (b * a)) * a) * a := by rw [mul_assoc, ha, mul_one]
        _ = ((b * a) * (b * a) * (b * a)) * a := by rw [h1, h2, hinv]
  have hbaab : (b * a) * (a * b) = 1 := by
    calc (b * a) * (a * b) = b * (a * a) * b := by group
      _ = 1 := by rw [ha, mul_one]; exact hb
  have habba : (a * b) * (b * a) = 1 := by
    calc (a * b) * (b * a) = a * (b * b) * a := by group
      _ = 1 := by rw [hb, mul_one]; exact ha
  have hsq_conj : (c * (a * b) * c = (a * b) * (a * b) ∨ c * (a * b) * c = (b * a) * (b * a)) →
      c * (a * b) * c = a * b ∨ c * (a * b) * c = b * a := by
    intro h
    rcases h with h1 | h1
    · have h2 : a * b = (a * b) * (a * b) * (a * b) * (a * b) := by
        calc a * b = (c * c) * (a * b) * (c * c) := by rw [hc, one_mul, mul_one]
          _ = c * (c * (a * b) * c) * c := by group
          _ = c * ((a * b) * (a * b)) * c := by rw [h1]
          _ = (c * (a * b) * c) * (c * (a * b) * c) := by
              calc c * ((a * b) * (a * b)) * c = c * (a * b) * (c * c) * (a * b) * c := by rw [hc, mul_one]; group
                _ = _ := by group
          _ = (a * b) * (a * b) * (a * b) * (a * b) := by rw [h1]; group
      have h3 : (a * b) * (a * b) * (a * b) = 1 :=
        mul_left_cancel (a := a * b) (by simpa [mul_assoc] using h2.symm)
      right; rw [h1]
      calc (a * b) * (a * b) = (a * b) * (a * b) * ((a * b) * (b * a)) := by rw [habba, mul_one]
        _ = ((a * b) * (a * b) * (a * b)) * (b * a) := by group
        _ = b * a := by rw [h3, one_mul]
    · have h1i : c * (b * a) * c = (a * b) * (a * b) := by
        have := congrArg Inv.inv h1
        simp only [mul_inv_rev, hainv, hbinv, hcinv, mul_assoc] at this
        simpa [mul_assoc] using this
      have h2 : a * b = (a * b) * (a * b) * (a * b) * (a * b) := by
        calc a * b = (c * c) * (a * b) * (c * c) := by rw [hc, one_mul, mul_one]
          _ = c * (c * (a * b) * c) * c := by group
          _ = c * ((b * a) * (b * a)) * c := by rw [h1]
          _ = (c * (b * a) * c) * (c * (b * a) * c) := by
              calc c * ((b * a) * (b * a)) * c = c * (b * a) * (c * c) * (b * a) * c := by rw [hc, mul_one]; group
                _ = _ := by group
          _ = (a * b) * (a * b) * (a * b) * (a * b) := by rw [h1i]; group
      have h3 : (a * b) * (a * b) * (a * b) = 1 :=
        mul_left_cancel (a := a * b) (by simpa [mul_assoc] using h2.symm)
      left; rw [h1]
      have h3i : (b * a) * (b * a) * (b * a) = 1 := by
        have := congrArg Inv.inv h3
        simp only [mul_inv_rev, hainv, hbinv, inv_one, mul_assoc] at this
        simpa [mul_assoc] using this
      calc (b * a) * (b * a) = (b * a) * (b * a) * ((b * a) * (a * b)) := by rw [hbaab, mul_one]
        _ = ((b * a) * (b * a) * (b * a)) * (a * b) := by group
        _ = a * b := by rw [h3i, one_mul]
  let W16 : List G := [a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c]
  have hW16prod : W16.prod = 1 := metabelian_W16_prod_eq_one hM ha hb hc
  by_cases hnd : ∀ i j, i < j → j < 16 → (W16.take i).prod ≠ (W16.take j).prod
  · obtain ⟨C, hClen⟩ := cayley_cycle_of_word SG W16 (by simp [W16])
      (fun i hi => by have : i < 16 := hi; interval_cases i <;> assumption) hW16prod hnd
    exact ⟨C, 4, by omega, by simpa [W16] using hClen⟩
  · push_neg at hnd
    obtain ⟨i, j, hij, hj, hcoll⟩ := hnd
    haveI hAnormal : A.Normal := ⟨fun x hx g => derivedSubgroup_normal g x hx⟩
    let Q := G ⧸ A
    let π : G →* Q := QuotientGroup.mk' A
    have hQcomm : ∀ u v : G, π u * π v = π v * π u := fun u v => by
      rw [← map_mul, ← map_mul]
      apply QuotientGroup.eq.mpr
      have : (u * v)⁻¹ * (v * u) = v⁻¹ * (u⁻¹ * v * u * v⁻¹) * v := by group
      rw [this]
      exact derivedSubgroup_normal v⁻¹ _ (comm_mem_derived u⁻¹ v)
    letI : CommGroup Q := { (inferInstance : Group Q) with
      mul_comm := fun x y => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective A x
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective A y
        exact hQcomm u v }
    let pa : Q := π a
    let pb : Q := π b
    let pc : Q := π c
    have hpa2 : pa * pa = 1 := by show π a * π a = 1; rw [← map_mul, ha, map_one]
    have hpb2 : pb * pb = 1 := by show π b * π b = 1; rw [← map_mul, hb, map_one]
    have hpc2 : pc * pc = 1 := by show π c * π c = 1; rw [← map_mul, hc, map_one]
    have hpa1 : pa ≠ 1 := fun h => haA ((QuotientGroup.eq_one_iff a).mp h)
    have hpb1 : pb ≠ 1 := fun h => hbA ((QuotientGroup.eq_one_iff b).mp h)
    have hpc1 : pc ≠ 1 := fun h => hcA ((QuotientGroup.eq_one_iff c).mp h)
    have hpac1 : pa * pc ≠ 1 := fun h => hacA ((QuotientGroup.eq_one_iff (a * c)).mp (by rwa [map_mul]))
    have hpbc1 : pb * pc ≠ 1 := fun h => hbcA ((QuotientGroup.eq_one_iff (b * c)).mp (by rwa [map_mul]))
    let qval : Bool × Bool × Bool → Q := fun t =>
      (if t.1 then pa else 1) * (if t.2.1 then pb else 1) * (if t.2.2 then pc else 1)
    have hqval_mul : ∀ t1 t2 : Bool × Bool × Bool,
        qval t1 * qval t2 = qval (xor t1.1 t2.1, xor t1.2.1 t2.2.1, xor t1.2.2 t2.2.2) := by
      rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
        simp only [qval, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
          ↓reduceIte, one_mul, mul_one]
      all_goals
        first
        | rfl
        | exact hpa2
        | exact hpb2
        | exact hpc2
        | (calc _ = (pa * pa) * _ := by ac_rfl; simp [hpa2, hpb2, hpc2])
        | (calc _ = (pb * pb) * _ := by ac_rfl; simp [hpa2, hpb2, hpc2])
        | (calc _ = (pc * pc) * _ := by ac_rfl; simp [hpa2, hpb2, hpc2])
        | (calc _ = (pa * pa) * (pb * pb) := by ac_rfl; simp [hpa2, hpb2])
        | (calc _ = (pa * pa) * (pc * pc) := by ac_rfl; simp [hpa2, hpc2])
        | (calc _ = (pb * pb) * (pc * pc) := by ac_rfl; simp [hpb2, hpc2])
        | (calc _ = (pa * pa) * (pb * pb) * _ := by ac_rfl; simp [hpa2, hpb2, hpc2])
        | (calc _ = (pa * pa) * (pc * pc) * _ := by ac_rfl; simp [hpa2, hpb2, hpc2])
        | (calc _ = (pb * pb) * (pc * pc) * _ := by ac_rfl; simp [hpa2, hpb2, hpc2])
        | (calc _ = (pa * pa) * (pb * pb) * (pc * pc) := by ac_rfl; simp [hpa2, hpb2, hpc2])
        | ac_rfl
    have hqval_ne : ∀ t1 t2 : Bool × Bool × Bool,
        (xor t1.1 t2.1, xor t1.2.1 t2.2.1, xor t1.2.2 t2.2.2) ∈
          [(true, false, false), (false, true, false), (false, false, true),
           (true, false, true), (false, true, true)] →
        qval t1 ≠ qval t2 := by
      intro t1 t2 hmem hEq
      have hsq : qval t1 * qval t1 = 1 := by
        rw [hqval_mul]; simp [qval]
      have h1 : qval (xor t1.1 t2.1, xor t1.2.1 t2.2.1, xor t1.2.2 t2.2.2) = 1 := by
        rw [← hqval_mul, ← hEq, hsq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h
      · rw [h] at h1; exact hpa1 (by simpa [qval] using h1)
      · rw [h] at h1; exact hpb1 (by simpa [qval] using h1)
      · rw [h] at h1; exact hpc1 (by simpa [qval] using h1)
      · rw [h] at h1; exact hpac1 (by simpa [qval] using h1)
      · rw [h] at h1; exact hpbc1 (by simpa [qval] using h1)
    have hsub : ((W16.drop i).take (j - i)).prod = 1 := by
      have hsplit : W16.take j = W16.take i ++ (W16.drop i).take (j - i) := by
        rw [← List.take_append_drop i (W16.take j)]
        congr 1
        · rw [List.take_take, Nat.min_eq_left (by omega)]
        · rw [List.drop_take]
      rw [hsplit, List.prod_append] at hcoll
      exact mul_left_cancel (a := (W16.take i).prod) (by rw [mul_one]; exact hcoll.symm)
    have hcomp : (W16.drop j).prod * (W16.take i).prod = 1 := by
      have h1 : W16.take j ++ W16.drop j = W16 := List.take_append_drop j W16
      have h2 : (W16.take j).prod * (W16.drop j).prod = 1 := by rw [← List.prod_append, h1]; exact hW16prod
      rw [← hcoll] at h2
      have h3 : (W16.drop j).prod = (W16.take i).prod⁻¹ := eq_inv_of_mul_eq_one_right h2
      rw [h3, inv_mul_cancel]
    have strip_a : ∀ u : G, a * u * a = 1 → u = 1 := fun u h => by
      calc u = (a * a) * u * (a * a) := by rw [ha, one_mul, mul_one]
        _ = a * (a * u * a) * a := by group
        _ = 1 := by rw [h, mul_one]; exact ha
    have strip_b : ∀ u : G, b * u * b = 1 → u = 1 := fun u h => by
      calc u = (b * b) * u * (b * b) := by rw [hb, one_mul, mul_one]
        _ = b * (b * u * b) * b := by group
        _ = 1 := by rw [h, mul_one]; exact hb
    have strip_c : ∀ u : G, c * u * c = 1 → u = 1 := fun u h => by
      calc u = (c * c) * u * (c * c) := by rw [hc, one_mul, mul_one]
        _ = c * (c * u * c) * c := by group
        _ = 1 := by rw [h, mul_one]; exact hc
    have hrel_baba : b * a * b * a = 1 → a * b * a * b = 1 := fun h => by
      have := congrArg Inv.inv h
      simp only [mul_inv_rev, hainv, hbinv, inv_one, mul_assoc] at this
      simpa [mul_assoc] using this
    have hrel_abcabc : a * b * c * a * b * c = 1 → c * (a * b) * c = b * a := fun h => by
      have h1 : (a * b) * (c * (a * b) * c) = 1 := by simpa [mul_assoc] using h
      calc c * (a * b) * c = ((b * a) * (a * b)) * (c * (a * b) * c) := by rw [hbaab, one_mul]
        _ = (b * a) * ((a * b) * (c * (a * b) * c)) := by group
        _ = b * a := by rw [h1, mul_one]
    have hrel_cabcba : c * a * b * c * b * a = 1 → c * (a * b) * c = a * b := fun h => by
      have h1 : (c * (a * b) * c) * (b * a) = 1 := by simpa [mul_assoc] using h
      calc c * (a * b) * c = (c * (a * b) * c) * ((b * a) * (a * b)) := by rw [hbaab, mul_one]
        _ = ((c * (a * b) * c) * (b * a)) * (a * b) := by group
        _ = a * b := by rw [h1, one_mul]
    have hrel_ababcabc : a * b * a * b * c * a * b * c = 1 → c * (a * b) * c = (b * a) * (b * a) := fun h => by
      have h1 : (a * b) * (a * b) * (c * (a * b) * c) = 1 := by simpa [mul_assoc] using h
      have hinv2 : ((b * a) * (b * a)) * ((a * b) * (a * b)) = 1 := by
        calc (b * a) * (b * a) * ((a * b) * (a * b)) = (b * a) * ((b * a) * (a * b)) * (a * b) := by group
          _ = 1 := by rw [hbaab, mul_one]; exact hbaab
      calc c * (a * b) * c = (((b * a) * (b * a)) * ((a * b) * (a * b))) * (c * (a * b) * c) := by rw [hinv2, one_mul]
        _ = ((b * a) * (b * a)) * ((a * b) * (a * b) * (c * (a * b) * c)) := by group
        _ = (b * a) * (b * a) := by rw [h1, mul_one]
    have hrel_cabcbaba : c * a * b * c * b * a * b * a = 1 → c * (a * b) * c = (a * b) * (a * b) := fun h => by
      have h1 : (c * (a * b) * c) * ((b * a) * (b * a)) = 1 := by simpa [mul_assoc] using h
      have hinv2 : ((b * a) * (b * a)) * ((a * b) * (a * b)) = 1 := by
        calc (b * a) * (b * a) * ((a * b) * (a * b)) = (b * a) * ((b * a) * (a * b)) * (a * b) := by group
          _ = 1 := by rw [hbaab, mul_one]; exact hbaab
      calc c * (a * b) * c = (c * (a * b) * c) * (((b * a) * (b * a)) * ((a * b) * (a * b))) := by rw [hinv2, mul_one]
        _ = ((c * (a * b) * c) * ((b * a) * (b * a))) * ((a * b) * (a * b)) := by group
        _ = (a * b) * (a * b) := by rw [h1, one_mul]
    have hrel_abc_perm :
        (a * b * c = 1 ∨ b * c * a = 1 ∨ c * a * b = 1 ∨
         c * b * a = 1 ∨ b * a * c = 1 ∨ a * c * b = 1) → a * b * c = 1 := by
      intro h
      rcases h with h1 | h1 | h1 | h1 | h1 | h1
      · exact h1
      · exact strip_a (a * b * c) (by
          calc a * (a * b * c) * a = (a * a) * (b * c * a) := by group
            _ = 1 := by rw [ha, one_mul, h1])
      · exact strip_c (a * b * c) (by
          calc c * (a * b * c) * c = (c * a * b) * (c * c) := by group
            _ = 1 := by rw [hc, mul_one, h1])
      · have := congrArg Inv.inv h1
        simp only [mul_inv_rev, hainv, hbinv, hcinv, inv_one, mul_assoc] at this
        simpa [mul_assoc] using this
      · have h2 : c * b * a = 1 := strip_c (c * b * a) (by
          calc c * (c * b * a) * c = (c * c) * (b * a * c) := by group
            _ = 1 := by rw [hc, one_mul, h1])
        have := congrArg Inv.inv h2
        simp only [mul_inv_rev, hainv, hbinv, hcinv, inv_one, mul_assoc] at this
        simpa [mul_assoc] using this
      · have h2 : c * b * a = 1 := strip_a (c * b * a) (by
          calc a * (c * b * a) * a = (a * c * b) * (a * a) := by group
            _ = 1 := by rw [ha, mul_one, h1])
        have := congrArg Inv.inv h2
        simp only [mul_inv_rev, hainv, hbinv, hcinv, inv_one, mul_assoc] at this
        simpa [mul_assoc] using this
    have hπ_pref : ∀ k (hk : k < 16), π (W16.take k).prod =
        match k with
        | 0 => qval (false, false, false) | 1 => qval (true, false, false)
        | 2 => qval (true, true, false)   | 3 => qval (false, true, false)
        | 4 => qval (false, false, false) | 5 => qval (false, false, true)
        | 6 => qval (true, false, true)   | 7 => qval (true, true, true)
        | 8 => qval (true, true, false)   | 9 => qval (true, false, false)
        | 10 => qval (false, false, false)| 11 => qval (false, true, false)
        | 12 => qval (true, true, false)  | 13 => qval (true, true, true)
        | 14 => qval (true, false, true)  | _ => qval (false, false, true) := by
      intro k hk
      have hstep_a : ∀ t, qval t * pa = qval (xor t.1 true, t.2.1, t.2.2) := fun t => by
        have := hqval_mul t (true, false, false); simpa [qval] using this
      have hstep_b : ∀ t, qval t * pb = qval (t.1, xor t.2.1 true, t.2.2) := fun t => by
        have := hqval_mul t (false, true, false); simpa [qval] using this
      have hstep_c : ∀ t, qval t * pc = qval (t.1, t.2.1, xor t.2.2 true) := fun t => by
        have := hqval_mul t (false, false, true); simpa [qval] using this
      have h0 : π (W16.take 0).prod = qval (false, false, false) := by simp [W16, qval]
      have h1 : π (W16.take 1).prod = qval (true, false, false) := by
        rw [take_succ_prod W16 0 (by simp [W16]), map_mul, h0]; simpa [W16] using hstep_a (false, false, false)
      have h2 : π (W16.take 2).prod = qval (true, true, false) := by
        rw [take_succ_prod W16 1 (by simp [W16]), map_mul, h1]; simpa [W16] using hstep_b (true, false, false)
      have h3 : π (W16.take 3).prod = qval (false, true, false) := by
        rw [take_succ_prod W16 2 (by simp [W16]), map_mul, h2]; simpa [W16] using hstep_a (true, true, false)
      have h4 : π (W16.take 4).prod = qval (false, false, false) := by
        rw [take_succ_prod W16 3 (by simp [W16]), map_mul, h3]; simpa [W16] using hstep_b (false, true, false)
      have h5 : π (W16.take 5).prod = qval (false, false, true) := by
        rw [take_succ_prod W16 4 (by simp [W16]), map_mul, h4]; simpa [W16] using hstep_c (false, false, false)
      have h6 : π (W16.take 6).prod = qval (true, false, true) := by
        rw [take_succ_prod W16 5 (by simp [W16]), map_mul, h5]; simpa [W16] using hstep_a (false, false, true)
      have h7 : π (W16.take 7).prod = qval (true, true, true) := by
        rw [take_succ_prod W16 6 (by simp [W16]), map_mul, h6]; simpa [W16] using hstep_b (true, false, true)
      have h8 : π (W16.take 8).prod = qval (true, true, false) := by
        rw [take_succ_prod W16 7 (by simp [W16]), map_mul, h7]; simpa [W16] using hstep_c (true, true, true)
      have h9 : π (W16.take 9).prod = qval (true, false, false) := by
        rw [take_succ_prod W16 8 (by simp [W16]), map_mul, h8]; simpa [W16] using hstep_b (true, true, false)
      have h10 : π (W16.take 10).prod = qval (false, false, false) := by
        rw [take_succ_prod W16 9 (by simp [W16]), map_mul, h9]; simpa [W16] using hstep_a (true, false, false)
      have h11 : π (W16.take 11).prod = qval (false, true, false) := by
        rw [take_succ_prod W16 10 (by simp [W16]), map_mul, h10]; simpa [W16] using hstep_b (false, false, false)
      have h12 : π (W16.take 12).prod = qval (true, true, false) := by
        rw [take_succ_prod W16 11 (by simp [W16]), map_mul, h11]; simpa [W16] using hstep_a (false, true, false)
      have h13 : π (W16.take 13).prod = qval (true, true, true) := by
        rw [take_succ_prod W16 12 (by simp [W16]), map_mul, h12]; simpa [W16] using hstep_c (true, true, false)
      have h14 : π (W16.take 14).prod = qval (true, false, true) := by
        rw [take_succ_prod W16 13 (by simp [W16]), map_mul, h13]; simpa [W16] using hstep_b (true, true, true)
      have h15 : π (W16.take 15).prod = qval (false, false, true) := by
        rw [take_succ_prod W16 14 (by simp [W16]), map_mul, h14]; simpa [W16] using hstep_a (true, false, true)
      interval_cases k <;> assumption
    have hπ_eq : π (W16.take i).prod = π (W16.take j).prod := congrArg π hcoll
    rw [hπ_pref i (by omega), hπ_pref j hj] at hπ_eq
    have hi16 : i < 16 := by omega
    interval_cases i <;> interval_cases j <;>
      simp only [W16, List.drop, List.take, List.prod_cons, List.prod_nil, mul_one, one_mul] at hsub hcomp hπ_eq
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hab_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inl (by simpa [mul_assoc] using hsub))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; right; right; right; left; apply hcub_comm; right
      have h1 : (a * b) * (a * b) * c * (a * b) = 1 := by simpa [mul_assoc] using hsub
      have hinv2 : ((b * a) * (b * a)) * ((a * b) * (a * b)) = 1 := by
        calc (b * a) * (b * a) * ((a * b) * (a * b)) = (b * a) * ((b * a) * (a * b)) * (a * b) := by group
          _ = 1 := by rw [hbaab, mul_one]; exact hbaab
      calc c = (((b * a) * (b * a)) * ((a * b) * (a * b))) * c * ((a * b) * (b * a)) := by rw [hinv2, habba, one_mul, mul_one]
        _ = ((b * a) * (b * a)) * ((a * b) * (a * b) * c * (a * b)) * (b * a) := by group
        _ = (b * a) * (b * a) * (b * a) := by rw [h1, mul_one]
    · rcases hsq_conj (Or.inr (hrel_ababcabc (by simpa [mul_assoc] using hsub))) with h | h
      · exact close_rel (Or.inr (Or.inl h))
      · exact close_rel (Or.inr (Or.inr (Or.inl h)))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; right; right; left; apply hrel_abcabc
      exact strip_b _ (strip_a _ (by simpa [mul_assoc] using hsub))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd (strip_c _ (strip_b _ (strip_a _ (strip_b _ (strip_a _ (by simpa [mul_assoc] using hsub)))))) hab_ne1
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [mul_assoc] using hcomp)))))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hba_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; right; right; left; apply hrel_abcabc
      exact strip_b _ (by simpa [mul_assoc] using hsub)
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd (strip_c _ (strip_b _ (strip_a _ (strip_b _ (by simpa [mul_assoc] using hsub))))) hab_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hab_ne1
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [mul_assoc] using hsub)))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inr (Or.inl (hrel_abcabc (by simpa [mul_assoc] using hsub)))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd (strip_c _ (strip_b _ (strip_a _ (by simpa [mul_assoc] using hsub)))) hab_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; right; left; apply hrel_cabcba
      exact strip_b _ (strip_a _ (by simpa [mul_assoc] using hsub))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inl (by simpa [mul_assoc] using hcomp)))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inl (by simpa [mul_assoc] using hsub))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd (strip_c _ (strip_b _ (by simpa [mul_assoc] using hsub))) hab_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; right; left; apply hrel_cabcba
      exact strip_b _ (by simpa [mul_assoc] using hsub)
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · have h1 : c * a * b = 1 := strip_a _ (by
        calc a * (c * a * b) * a = a * c * (a * b * a) := by group
          _ = 1 := by simpa [mul_assoc] using hcomp)
      exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inl h1))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inl (by simpa [mul_assoc] using hsub)))))))))
    · exact absurd (strip_c _ (by simpa [mul_assoc] using hsub)) hab_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inl (hrel_cabcba (by simpa [mul_assoc] using hsub))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · rcases hsq_conj (Or.inl (hrel_cabcbaba (by simpa [mul_assoc] using hsub))) with h | h
      · exact close_rel (Or.inr (Or.inl h))
      · exact close_rel (Or.inr (Or.inr (Or.inl h)))
    · have h0 : a * b * c * b * a * b * a = 1 := strip_c _ (by simpa [mul_assoc] using hsub)
      apply close_rel; right; right; right; right
      have h1 : (a * b) * c * ((b * a) * (b * a)) = 1 := by simpa [mul_assoc] using h0
      have hinv2 : ((b * a) * (b * a)) * ((a * b) * (a * b)) = 1 := by
        calc (b * a) * (b * a) * ((a * b) * (a * b)) = (b * a) * ((b * a) * (a * b)) * (a * b) := by group
          _ = 1 := by rw [hbaab, mul_one]; exact hbaab
      have h2 : c = a * b := by
        calc c = ((b * a) * (a * b)) * c * (((b * a) * (b * a)) * ((a * b) * (a * b))) := by rw [hbaab, hinv2, one_mul, mul_one]
          _ = (b * a) * ((a * b) * c * ((b * a) * (b * a))) * ((a * b) * (a * b)) := by group
          _ = (b * a) * (a * b) * (a * b) := by rw [h1, mul_one]; group
          _ = a * b := by rw [hbaab, one_mul]
      rw [h2]; exact hc
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hab_ne1
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [mul_assoc] using hsub)))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; right; right; right; right
      have h1 : (a * b) * c * ((b * a) * (b * a)) = 1 := by simpa [mul_assoc] using hsub
      have hinv2 : ((b * a) * (b * a)) * ((a * b) * (a * b)) = 1 := by
        calc (b * a) * (b * a) * ((a * b) * (a * b)) = (b * a) * ((b * a) * (a * b)) * (a * b) := by group
          _ = 1 := by rw [hbaab, mul_one]; exact hbaab
      have h2 : c = a * b := by
        calc c = ((b * a) * (a * b)) * c * (((b * a) * (b * a)) * ((a * b) * (a * b))) := by rw [hbaab, hinv2, one_mul, mul_one]
          _ = (b * a) * ((a * b) * c * ((b * a) * (b * a))) * ((a * b) * (a * b)) := by group
          _ = (b * a) * (a * b) * (a * b) := by rw [h1, mul_one]; group
          _ = a * b := by rw [hbaab, one_mul]
      rw [h2]; exact hc
    · have h1 : c * a * b * c * b * a * b * a = 1 := by
        calc c * a * b * c * b * a * b * a = c * (a * b * c * b * a * b * a * c) * c := by
               calc c * a * b * c * b * a * b * a = c * a * b * c * b * a * b * a * (c * c) := by rw [hc, mul_one]
                 _ = _ := by group
          _ = 1 := by rw [show a * b * c * b * a * b * a * c = 1 by simpa [mul_assoc] using hsub, mul_one]; exact hc
      rcases hsq_conj (Or.inl (hrel_cabcbaba h1)) with h | h
      · exact close_rel (Or.inr (Or.inl h))
      · exact close_rel (Or.inr (Or.inr (Or.inl h)))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; left; apply hrel_baba
      exact strip_c _ (strip_b _ (strip_a _ (by simpa [mul_assoc] using hsub)))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · have h1 : c * b * a = 1 := strip_b _ (by simpa [mul_assoc] using hsub)
      exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; left; apply hrel_baba
      exact strip_c _ (strip_b _ (by simpa [mul_assoc] using hsub))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [mul_assoc] using hsub))))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; left; apply hrel_baba
      exact strip_c _ (by simpa [mul_assoc] using hsub)
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · have h1 : c * (a * b) * c = (b * a) * (b * a) := by
        have hinv := congrArg Inv.inv (show c * b * a * b * a * c * b * a = 1 by simpa [mul_assoc] using hsub)
        simp only [mul_inv_rev, hainv, hbinv, hcinv, inv_one, mul_assoc] at hinv
        have hconj : (c * (a * b) * c) * ((a * b) * (a * b)) = 1 := by
          calc (c * (a * b) * c) * ((a * b) * (a * b))
              = c * (a * b * c * a * b * a * b * c) * c := by
                  calc (c * (a * b) * c) * ((a * b) * (a * b))
                      = (c * (a * b) * c) * ((a * b) * (a * b)) * (c * c) := by rw [hc, mul_one]
                    _ = _ := by group
            _ = 1 := by rw [show a * b * c * a * b * a * b * c = 1 by simpa [mul_assoc] using hinv, mul_one]; exact hc
        have hinv2 : ((a * b) * (a * b)) * ((b * a) * (b * a)) = 1 := by
          calc (a * b) * (a * b) * ((b * a) * (b * a)) = (a * b) * ((a * b) * (b * a)) * (b * a) := by group
            _ = 1 := by rw [habba, mul_one]; exact habba
        calc c * (a * b) * c = (c * (a * b) * c) * (((a * b) * (a * b)) * ((b * a) * (b * a))) := by rw [hinv2, mul_one]
          _ = ((c * (a * b) * c) * ((a * b) * (a * b))) * ((b * a) * (b * a)) := by group
          _ = (b * a) * (b * a) := by rw [hconj, one_mul]
      rcases hsq_conj (Or.inr h1) with h | h
      · exact close_rel (Or.inr (Or.inl h))
      · exact close_rel (Or.inr (Or.inr (Or.inl h)))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hba_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inl (hrel_baba (by simpa [mul_assoc] using hsub)))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · apply close_rel; right; right; right; left; apply hcub_comm; left
      have h1 : (b * a) * (b * a) * c * (b * a) = 1 := by simpa [mul_assoc] using hsub
      have hinv2 : ((a * b) * (a * b)) * ((b * a) * (b * a)) = 1 := by
        calc (a * b) * (a * b) * ((b * a) * (b * a)) = (a * b) * ((a * b) * (b * a)) * (b * a) := by group
          _ = 1 := by rw [habba, mul_one]; exact habba
      calc c = (((a * b) * (a * b)) * ((b * a) * (b * a))) * c * ((b * a) * (a * b)) := by rw [hinv2, hbaab, one_mul, mul_one]
        _ = ((a * b) * (a * b)) * ((b * a) * (b * a) * c * (b * a)) * (a * b) := by group
        _ = (a * b) * (a * b) * (a * b) := by rw [h1, mul_one]
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hab_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hba_ne1
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [mul_assoc] using hsub)))))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [mul_assoc] using hsub)))))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact close_rel (Or.inr (Or.inr (Or.inr (Or.inr (hrel_abc_perm (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [mul_assoc] using hsub))))))))))
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))
    · exact absurd hsub hba_ne1
    · exact absurd hπ_eq (hqval_ne _ _ (by decide))

/-- Theorem 12 (MASTER THEOREM I — Complete Unconditional All-Girth Closure of ALL 3-Involution
    Metabelian Cubic Cayley Graphs, Finite & Infinite):
    For EVERY metabelian group `G` (finite or infinite!) and EVERY 3 distinct involutions
    `a, b, c ∈ S`, `Cay(G, S)` ALWAYS contains a simple `C_4`, `C_8`, or `C_16` (NO girth hypothesis!). -/
theorem metabelian_3inv_all_girths_unconditional {G : Type*} [Group G]
    (hM : IsMetabelian G) (SG : SymGenSet G) {a b c : G}
    (haS : a ∈ SG.S) (hbS : b ∈ SG.S) (hcS : c ∈ SG.S)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasPowerCycle (CayleyGraph SG) := by
  let A := derivedSubgroup G
  have hAnorm : ∀ g x, x ∈ A → g * x * g⁻¹ ∈ A := derivedSubgroup_normal
  by_cases haA : a ∈ A
  · exact involution_in_abelian_normal_3inv SG A hAnorm hM hbS haS hb ha hab.symm haA
  by_cases hbA : b ∈ A
  · exact involution_in_abelian_normal_3inv SG A hAnorm hM haS hbS ha hb hab hbA
  by_cases hcA : c ∈ A
  · exact involution_in_abelian_normal_3inv SG A hAnorm hM haS hcS ha hc hac hcA
  by_cases habA : a * b ∈ A
  · by_cases hacA : a * c ∈ A
    · exact generalized_dihedral_3inv_all_girths SG haS hbS hcS ha hb hc hab hac hbc (hM _ _ habA hacA)
    · have hbcA : b * c ∉ A := fun hbc_in => hacA (by
        have : a * c = (a * b) * (b * c) := by
          calc a * c = a * (b * b) * c := by rw [hb, mul_one]
            _ = (a * b) * (b * c) := by group
        rw [this]; exact A.mul_mem habA hbc_in)
      exact metabelian_3inv_core hM SG haS hbS hcS ha hb hc hab hac hbc haA hbA hcA hacA hbcA
  · by_cases hacA : a * c ∈ A
    · have hcbA : c * b ∉ A := fun hcb_in => habA (by
        have : a * b = (a * c) * (c * b) := by
          calc a * b = a * (c * c) * b := by rw [hc, mul_one]
            _ = (a * c) * (c * b) := by group
        rw [this]; exact A.mul_mem hacA hcb_in)
      exact metabelian_3inv_core hM SG haS hcS hbS ha hc hb hac hab hbc.symm haA hcA hbA habA hcbA
    · by_cases hbcA : b * c ∈ A
      · have hcaA : c * a ∉ A := fun hca_in => hacA (by
          have := A.inv_mem hca_in
          have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
          have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
          simpa [mul_inv_rev, hainv, hcinv] using this)
        have hbaA : b * a ∉ A := fun hba_in => habA (by
          have := A.inv_mem hba_in
          have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
          have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
          simpa [mul_inv_rev, hainv, hbinv] using this)
        exact metabelian_3inv_core hM SG hbS hcS haS hb hc ha hbc hab.symm hac.symm hbA hcA haA hbaA hcaA
      · exact metabelian_3inv_core hM SG haS hbS hcS ha hb hc hab hac hbc haA hbA hcA hacA hbcA

end E64Wave10Agent1
