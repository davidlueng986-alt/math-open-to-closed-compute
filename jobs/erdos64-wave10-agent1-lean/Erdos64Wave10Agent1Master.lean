import Erdos64Wave10Agent1Core
import Erdos64Wave10Agent1Metabelian3

namespace E64Wave10Agent1

/-! ### Part IV: All-Girth 1-Involution Metabelian (`s^2 ∈ A`) & Exponent-2-Abelianization Master Closure -/

/-- Theorem 13 (All-Girth `t * s^2 * t = s⁻²` Closure):
    In ANY group `G` (finite or infinite, NOT necessarily metabelian!) with `t, s ∈ S`
    (`t^2 = 1, s^2 ≠ 1, t ≠ s, t ≠ s⁻¹`) satisfying `t * (s * s) * t = s⁻¹ * s⁻¹`,
    `Cay(G, S)` ALWAYS contains a simple `C_4`, `C_8`, or `C_16`. -/
theorem ts2_inv_1inv_all_girths {G : Type*} [Group G] (SG : SymGenSet G) {t s : G}
    (htS : t ∈ SG.S) (hsS : s ∈ SG.S)
    (ht : t * t = 1) (hs2 : s * s ≠ 1) (hts : t ≠ s) (htsinv : t ≠ s⁻¹)
    (hts2 : t * (s * s) * t = s⁻¹ * s⁻¹) :
    HasPowerCycle (CayleyGraph SG) := by
  let x : G := s * s
  let y : G := t * s
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hsinvS : s⁻¹ ∈ SG.S := SG.inv_mem hsS
  have hxinv : x⁻¹ = s⁻¹ * s⁻¹ := by show (s * s)⁻¹ = s⁻¹ * s⁻¹; rw [mul_inv_rev]
  have hyinv : y⁻¹ = s⁻¹ * t := by show (t * s)⁻¹ = s⁻¹ * t; rw [mul_inv_rev, htinv]
  have hyxy : y * x * y⁻¹ = x⁻¹ := by
    rw [hyinv, hxinv]
    calc (t * s) * (s * s) * (s⁻¹ * t) = t * (s * s) * t := by group
      _ = s⁻¹ * s⁻¹ := hts2
  have hyx : y * x = x⁻¹ * y := by
    calc y * x = (y * x * y⁻¹) * y := by group
      _ = x⁻¹ * y := by rw [hyxy]
  have hyxi : y * x⁻¹ = x * y := by
    have h1 : y * x⁻¹ * y⁻¹ = x := by
      calc y * x⁻¹ * y⁻¹ = (y * x * y⁻¹)⁻¹ := by group
        _ = x := by rw [hyxy, inv_inv]
    calc y * x⁻¹ = (y * x⁻¹ * y⁻¹) * y := by group
      _ = x * y := by rw [h1]
  have hy2x : (y * y) * x = x * (y * y) := by
    calc (y * y) * x = y * (y * x) := by group
      _ = y * (x⁻¹ * y) := by rw [hyx]
      _ = (y * x⁻¹) * y := by group
      _ = x * (y * y) := by rw [hyxi]; group
  have htx : t * x * t = x⁻¹ := by rw [hxinv]; exact hts2
  have hty : t * y * t = x * y⁻¹ := by
    rw [hyinv]; simp only [x, y]
    calc t * (t * s) * t = (t * t) * s * t := by group
      _ = s * t := by rw [ht, one_mul]
      _ = (s * s) * (s⁻¹ * t) := by group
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
        · rw [hyxy]; exact H.inv_mem (Subgroup.subset_closure (by simp))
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
        · have : y⁻¹ * x * y = x⁻¹ := by
            calc y⁻¹ * x * y = y⁻¹ * (y * x⁻¹) := by rw [hyxi]
              _ = x⁻¹ := by group
          rw [this]; exact H.inv_mem (Subgroup.subset_closure (by simp))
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
  -- Branch A: t ∈ K => s = t * y ∈ K, so either t ∈ H or s ∈ H (both force C_4 or C_8)!
  by_cases htK : t ∈ K
  · have hsK : s ∈ K := by
      have : t * y = s := by simp only [y]; rw [← mul_assoc, ht, one_mul]
      rw [← this]; exact K.mul_mem htK (Subgroup.subset_closure (by simp))
    -- Note: if t ∈ H, then s * t * s⁻¹ ∈ H commutes with t; if t ∉ H, then s = (t * y⁻¹) * (y * y) ∈ H and t * s * t ∈ H!
    -- Build the abelian subgroup H' = H as a subgroup of G? Wait: H is normal in K, so we can apply
    -- Theorems 7/8 directly by lifting to the subgroup K, OR simply note that:
    --   - If t ∈ H: t and s * t * s⁻¹ ∈ H commute!
    --   - If t ∉ H: s ∈ H and t * s * t ∈ H commute!
    -- Even simpler: let H_sub : Subgroup K := H.subgroupOf K!
    -- Actually, we already know s * t * s⁻¹ ∈ H (if t ∈ H) or t * s * t ∈ H (if s ∈ H)!
    -- Look at `t ∈ H`: since s * s = x ∈ H, `t` and `s * t * s⁻¹` commute, AND `s ∉ H` (else t*s = s*t => C_4!).
    -- Even better: `K` is a group, `SG_K : SymGenSet K` has `t, s ∈ SG_K.S`, and `H_K : Subgroup K` IS globally normal in `K`!
    let SG_K : SymGenSet K := {
      S := { u : K | u.val ∈ SG.S }
      one_not_mem := SG.one_not_mem
      inv_mem := fun h => SG.inv_mem h
    }
    let H_K : Subgroup K := H.subgroupOf K
    have hHK_norm : ∀ g u : K, u ∈ H_K → g * u * g⁻¹ ∈ H_K := fun g u hu => hHnormK g.val g.prop u.val hu
    have hHK_comm : ∀ u v : K, u ∈ H_K → v ∈ H_K → u * v = v * u := fun u v hu hv => Subtype.ext (hHcomm u.val v.val hu hv)
    have lift_K : HasPowerCycle (CayleyGraph SG_K) → HasPowerCycle (CayleyGraph SG) := by
      rintro ⟨C, k, hk, hlen⟩
      let verts : List G := C.verts.map Subtype.val
      have hnd : verts.Nodup := C.nodup.map Subtype.val_injective
      let C' : SimpleCycle (CayleyGraph SG) := {
        verts := verts
        len_ge_three := by simp [verts]; exact C.len_ge_three
        nodup := hnd
        adj_cycle := fun i hi => by
          have hiC : i < C.verts.length := by simpa [verts] using hi
          have hC := C.adj_cycle i hiC
          simp only [verts, List.length_map, List.getElem_map, CayleyGraph] at *
          exact hC
      }
      exact ⟨C', k, hk, by simp [C', verts, hlen]⟩
    apply lift_K
    let tK : K := ⟨t, htK⟩
    let sK : K := ⟨s, hsK⟩
    have htK2 : tK * tK = 1 := Subtype.ext ht
    have htsK : tK ≠ sK := fun h => hts (congrArg Subtype.val h)
    have htsinvK : tK ≠ sK⁻¹ := fun h => htsinv (congrArg Subtype.val h)
    rcases hK_idx2 t htK with htH | htH'
    · exact involution_in_abelian_normal_1inv SG_K H_K hHK_norm hHK_comm htS hsS htK2 htsK htsinvK htH
    · have hsH : s ∈ H := by
        have : s = (t * y⁻¹) * (y * y) := by
          calc s = t * y := by simp only [y]; rw [← mul_assoc, ht, one_mul]
            _ = (t * y⁻¹) * (y * y) := by group
        rw [this]; exact H.mul_mem htH' (Subgroup.subset_closure (by simp))
      exact element_in_abelian_normal_1inv SG_K H_K hHK_norm hHK_comm htS hsS htK2 htsK htsinvK hsH
  -- Branch B: t ∉ K => K and K * t are DISJOINT!
  · have hdisj_K : ∀ u v : G, u ∈ K → v ∈ K → u ≠ v * t := fun u v hu hv hEq => by
      have : t ∈ K := by
        have : v⁻¹ * u = t := by rw [hEq, inv_mul_cancel_left]
        rw [← this]; exact K.mul_mem (K.inv_mem hv) hu
      exact htK this
    by_cases hs4 : s ^ 4 = 1
    · exact gen_order4_or_8_cycle SG hsS hs2 (Or.inl hs4)
    by_cases hs8 : s ^ 8 = 1
    · exact gen_order4_or_8_cycle SG hsS hs2 (Or.inr hs8)
    by_cases hy2 : (t * s) * (t * s) = 1
    · exact ts_inv_c4 SG htS hsS ht hts htsinv hy2
    have hx2 : x * x ≠ 1 := fun h => hs4 (by
      have : s ^ 4 = x * x := by simp only [x, show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
      rw [this]; exact h)
    have hx4 : x ^ 4 ≠ 1 := fun h => hs8 (by
      have : s ^ 8 = x ^ 4 := by simp only [x, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq]
      rw [this]; exact h)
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
          _ = (y * y) ^ (j / 2) * x⁻¹ * ((y * y) ^ (j / 2))⁻¹ := by rw [hyxy]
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
    have heven_y2 : ∀ (i : ℤ) (r : ℤ), (r = 2 ∨ r = -2) → x ^ i * y ^ r = 1 → x ^ (2 * i) = 1 := by
      intro i r hr hEq
      have hconj : y * (x ^ i * y ^ r) * y⁻¹ = 1 := by rw [hEq, mul_one, mul_inv_cancel]
      have hyxi : y * x ^ i * y⁻¹ = x ^ (-i) := by
        calc y * x ^ i * y⁻¹ = (y * x * y⁻¹) ^ i := by rw [conj_zpow]
          _ = (x⁻¹) ^ i := by rw [hyxy]
          _ = x ^ (-i) := by rw [inv_zpow, zpow_neg]
      have h2 : x ^ (-i) * y ^ r = 1 := by
        calc x ^ (-i) * y ^ r = (y * x ^ i * y⁻¹) * (y * y ^ r * y⁻¹) := by
               rw [hyxi]; congr 1
               rcases hr with rfl | rfl <;> simp [zpow_two, zpow_neg, sq] <;> group
          _ = y * (x ^ i * y ^ r) * y⁻¹ := by group
          _ = 1 := hconj
      have h3 : x ^ i = x ^ (-i) := by
        calc x ^ i = (x ^ i * y ^ r) * (y ^ r)⁻¹ := by group
          _ = (x ^ (-i) * y ^ r) * (y ^ r)⁻¹ := by rw [hEq, h2]
          _ = x ^ (-i) := by group
      calc x ^ (2 * i) = x ^ i * x ^ i := by rw [two_mul, zpow_add]
        _ = x ^ i * x ^ (-i) := by rw [← h3]
        _ = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
    have hx_mem : x ∈ K := Subgroup.subset_closure (by simp)
    have hy_mem : y ∈ K := Subgroup.subset_closure (by simp)
    let fK : ℤ × ℤ → G := fun p => x ^ p.1 * y ^ p.2
    have hfK_mem : ∀ p : ℤ × ℤ, fK p ∈ K := fun p =>
      K.mul_mem (K.zpow_mem hx_mem p.1) (K.zpow_mem hy_mem p.2)
    have hfK_eq : ∀ p q : ℤ × ℤ, fK p = fK q → x ^ (p.1 - q.1) * y ^ (p.2 - q.2) = 1 := by
      intro ⟨i1, j1⟩ ⟨i2, j2⟩ hEq
      have h1 : x ^ (-i2) * (x ^ i1 * y ^ j1) * y ^ (-j2) = x ^ (-i2) * (x ^ i2 * y ^ j2) * y ^ (-j2) := by
        rw [hEq]
      have hLHS : x ^ (-i2) * (x ^ i1 * y ^ j1) * y ^ (-j2) = x ^ (i1 - i2) * y ^ (j1 - j2) := by
        calc x ^ (-i2) * (x ^ i1 * y ^ j1) * y ^ (-j2)
            = (x ^ (-i2) * x ^ i1) * (y ^ j1 * y ^ (-j2)) := by group
          _ = x ^ (-i2 + i1) * y ^ (j1 + -j2) := by rw [← zpow_add, ← zpow_add]
          _ = x ^ (i1 - i2) * y ^ (j1 - j2) := by congr 2 <;> omega
      have hRHS : x ^ (-i2) * (x ^ i2 * y ^ j2) * y ^ (-j2) = 1 := by
        calc x ^ (-i2) * (x ^ i2 * y ^ j2) * y ^ (-j2)
            = (x ^ (-i2) * x ^ i2) * (y ^ j2 * y ^ (-j2)) := by group
          _ = 1 := by rw [← zpow_add, ← zpow_add, neg_add_cancel, add_neg_cancel, zpow_zero, mul_one]
      rw [hLHS, hRHS] at h1; exact h1
    have hfK_ne : ∀ p q : ℤ × ℤ, p ≠ q →
        (-2 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 2) → (-3 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 3) →
        fK p ≠ fK q := by
      intro ⟨i1, j1⟩ ⟨i2, j2⟩ hne hi hj hEq
      have h1 := hfK_eq (i1, j1) (i2, j2) hEq
      have hd2 : j1 - j2 = -3 ∨ j1 - j2 = -2 ∨ j1 - j2 = -1 ∨ j1 - j2 = 0 ∨ j1 - j2 = 1 ∨ j1 - j2 = 2 ∨ j1 - j2 = 3 := by omega
      rcases hd2 with h | h | h | h | h | h | h
      · exact hodd_y (i1 - i2) (j1 - j2) (by omega) h1
      · have h2i := heven_y2 (i1 - i2) (j1 - j2) (Or.inr h) h1
        have hcases : i1 - i2 = -2 ∨ i1 - i2 = -1 ∨ i1 - i2 = 0 ∨ i1 - i2 = 1 ∨ i1 - i2 = 2 := by omega
        rcases hcases with hi' | hi' | hi' | hi' | hi'
        · exact hx4 (by rw [hi'] at h2i; simpa using inv_eq_one.mp (by simpa [show (2 * (-2) : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
        · exact hx2 (by rw [hi'] at h2i; simpa [sq] using inv_eq_one.mp (by simpa [show (2 * (-1) : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
        · exact hy2 (by rw [hi', h] at h1; simpa [sq] using inv_eq_one.mp (by simpa [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h1))
        · exact hx2 (by rw [hi'] at h2i; simpa [zpow_two, sq] using h2i)
        · exact hx4 (by rw [hi'] at h2i; simpa [show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by rfl] using h2i)
      · exact hodd_y (i1 - i2) (j1 - j2) (by omega) h1
      · rw [h, zpow_zero, mul_one] at h1
        have hne_i : i1 - i2 ≠ 0 := fun hi0 => hne (Prod.ext (by omega) (by omega))
        have hcases : i1 - i2 = -2 ∨ i1 - i2 = -1 ∨ i1 - i2 = 1 ∨ i1 - i2 = 2 := by omega
        rcases hcases with hi' | hi' | hi' | hi'
        · exact hx2 (by rw [hi'] at h1; simpa [sq] using inv_eq_one.mp (by simpa [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h1))
        · exact hs2 (by rw [hi'] at h1; simpa [x] using h1)
        · exact hs2 (by rw [hi'] at h1; simpa [x] using h1)
        · exact hx2 (by rw [hi'] at h1; simpa [zpow_two, sq] using h1)
      · exact hodd_y (i1 - i2) (j1 - j2) (by omega) h1
      · have h2i := heven_y2 (i1 - i2) (j1 - j2) (Or.inl h) h1
        have hcases : i1 - i2 = -2 ∨ i1 - i2 = -1 ∨ i1 - i2 = 0 ∨ i1 - i2 = 1 ∨ i1 - i2 = 2 := by omega
        rcases hcases with hi' | hi' | hi' | hi' | hi'
        · exact hx4 (by rw [hi'] at h2i; simpa using inv_eq_one.mp (by simpa [show (2 * (-2) : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
        · exact hx2 (by rw [hi'] at h2i; simpa [sq] using inv_eq_one.mp (by simpa [show (2 * (-1) : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h2i))
        · exact hy2 (by rw [hi', h] at h1; simpa [zpow_two, sq] using h1)
        · exact hx2 (by rw [hi'] at h2i; simpa [zpow_two, sq] using h2i)
        · exact hx4 (by rw [hi'] at h2i; simpa [show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by rfl] using h2i)
      · exact hodd_y (i1 - i2) (j1 - j2) (by omega) h1
    -- Explicit 16-cycle L16_inv corresponding to W16_inv = tststsstStstssss:
    let L16 : List G := [
      fK (0,0), fK (0,0) * t, fK (0,1), fK (0,1) * t,
      fK (0,2), fK (0,2) * t, fK (0,3), fK (-1,2) * t,
      fK (-1,2), fK (-1,1) * t, fK (-1,1), fK (-2,0) * t,
      fK (-2,0), fK (-1,-1) * t, fK (-1,0), fK (0,-1) * t
    ]
    have hnd16 : L16.Nodup := by
      have hpair : ∀ i j : ℕ, i < j → j < 16 → L16[i]'(by simp [L16]; omega) ≠ L16[j]'(by simp [L16]; omega) := by
        intro i j hij hj
        interval_cases i <;> interval_cases j <;> simp only [L16, List.getElem_cons_zero, List.getElem_cons_succ]
        all_goals
          first
          | exact hdisj_K _ _ (hfK_mem _) (hfK_mem _)
          | exact fun h => hdisj_K _ _ (hfK_mem _) (hfK_mem _) h.symm
          | (apply hfK_ne; decide; omega; omega)
          | (intro h; exact hfK_ne _ _ (by decide) (by omega) (by omega) (mul_right_cancel h))
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      simp only [Fin.mk.injEq]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair i j hlt (by simpa [L16] using hj) hEq
      · exact hpair j i hgt (by simpa [L16] using hi) hEq.symm
    have adj_t_fwd : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fK p) (fK p * t) := fun p => by
      show (fK p)⁻¹ * (fK p * t) ∈ SG.S; simpa using htS
    have adj_t_bwd : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fK p * t) (fK p) := fun p =>
      (CayleyGraph SG).symm (adj_t_fwd p)
    have adj_s_bwd : ∀ i j : ℤ, (CayleyGraph SG).Adj (fK (i, j) * t) (fK (i, j + 1)) := fun i j => by
      show (fK (i, j) * t)⁻¹ * fK (i, j + 1) ∈ SG.S
      have hstep : fK (i, j) * t * s = fK (i, j + 1) := by
        simp only [fK]; rw [mul_assoc, mul_assoc, show t * s = y from rfl, ← zpow_add_one]
      rw [← hstep, mul_inv_rev, htinv]
      have : t * (fK (i, j))⁻¹ * (fK (i, j) * t * s) = s := by
        calc t * (fK (i, j))⁻¹ * (fK (i, j) * t * s) = (t * t) * s := by group
          _ = s := by rw [ht, one_mul]
      rw [this]; exact hsS
    have adj_si_fwd : ∀ i j : ℤ, (CayleyGraph SG).Adj (fK (i, j)) (fK (i, j - 1) * t) := fun i j =>
      (CayleyGraph SG).symm (by simpa [sub_add_cancel] using adj_s_bwd i (j - 1))
    -- Note: s = x * y⁻¹ * t! Check: x * y⁻¹ * t = (s * s) * (s⁻¹ * t) * t = s!
    have hs_eq : s = x * y⁻¹ * t := by
      rw [hyinv]; simp only [x]
      calc s = s * (t * t) := by rw [ht, mul_one]
        _ = (s * s) * (s⁻¹ * t) * t := by group
    have hyj_x_even : ∀ j : ℤ, j % 2 = 0 → y ^ j * x = x * y ^ j := fun j hj => by
      have hdiv := Int.ediv_add_emod j 2; rw [hj, add_zero] at hdiv
      have : y ^ j = (y * y) ^ (j / 2) := by
        calc y ^ j = y ^ (2 * (j / 2)) := by rw [hdiv]
          _ = (y ^ (2 : ℤ)) ^ (j / 2) := zpow_mul y 2 (j / 2)
          _ = (y * y) ^ (j / 2) := by rw [zpow_two, sq]
      rw [this]; exact hHcomm _ _ (H.zpow_mem (Subgroup.subset_closure (by simp)) (j / 2))
        (Subgroup.subset_closure (by simp))
    have hyj_x_odd : ∀ j : ℤ, j % 2 = 1 → y ^ j * x = x⁻¹ * y ^ j := fun j hj => by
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
    have adj_s_fwd_odd : ∀ i j : ℤ, j % 2 = 1 →
        (CayleyGraph SG).Adj (fK (i, j)) (fK (i - 1, j - 1) * t) := fun i j hj => by
      show (fK (i, j))⁻¹ * (fK (i - 1, j - 1) * t) ∈ SG.S
      have hstep : fK (i, j) * s = fK (i - 1, j - 1) * t := by
        simp only [fK]
        calc x ^ i * y ^ j * s = x ^ i * (y ^ j * x) * y⁻¹ * t := by rw [hs_eq]; group
          _ = x ^ i * (x⁻¹ * y ^ j) * y⁻¹ * t := by rw [hyj_x_odd j hj]
          _ = (x ^ i * x⁻¹) * (y ^ j * y⁻¹) * t := by group
          _ = x ^ (i - 1) * y ^ (j - 1) * t := by rw [zpow_sub_one, zpow_sub_one]
      rw [← hstep, inv_mul_cancel_left]; exact hsS
    have adj_s_fwd_even : ∀ i j : ℤ, j % 2 = 0 →
        (CayleyGraph SG).Adj (fK (i, j)) (fK (i + 1, j - 1) * t) := fun i j hj => by
      show (fK (i, j))⁻¹ * (fK (i + 1, j - 1) * t) ∈ SG.S
      have hstep : fK (i, j) * s = fK (i + 1, j - 1) * t := by
        simp only [fK]
        calc x ^ i * y ^ j * s = x ^ i * (y ^ j * x) * y⁻¹ * t := by rw [hs_eq]; group
          _ = x ^ i * (x * y ^ j) * y⁻¹ * t := by rw [hyj_x_even j hj]
          _ = (x ^ i * x) * (y ^ j * y⁻¹) * t := by group
          _ = x ^ (i + 1) * y ^ (j - 1) * t := by rw [zpow_add_one, zpow_sub_one]
      rw [← hstep, inv_mul_cancel_left]; exact hsS
    have hch16 : L16.IsChain (CayleyGraph SG).Adj := by
      simp only [L16, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨adj_t_fwd _, adj_s_bwd 0 0,
        adj_t_fwd _, adj_s_bwd 0 1,
        adj_t_fwd _, adj_s_bwd 0 2,
        adj_s_fwd_odd 0 3 (by omega), adj_t_bwd _,
        adj_si_fwd (-1) 2, adj_t_bwd _,
        adj_s_fwd_odd (-1) 1 (by omega), adj_t_bwd _,
        adj_s_fwd_even (-2) 0 (by omega), adj_s_bwd (-1) (-1),
        adj_s_fwd_even (-1) 0 (by omega)⟩
    have hwrap16 : (CayleyGraph SG).Adj (L16.getLast (by simp [L16])) (L16.head (by simp [L16])) := by
      simp only [L16, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
      exact adj_s_bwd 0 (-1)
    exact ⟨SimpleCycle.ofList L16 (by simp [L16]) hnd16 hch16 (by simp [L16]) hwrap16,
      4, by omega, by simp [SimpleCycle.ofList, L16]⟩

/-- Theorem 14 (MASTER THEOREM II — Complete Unconditional All-Girth Closure of 1-Involution
    Cubic Cayley Graphs with `t ∈ A ∨ s ∈ A ∨ s^2 ∈ A` for ANY Abelian Normal Subgroup `A`):
    Covers ALL 1-involution metabelian cubic Cayley graphs with `t ∈ G'`, `s ∈ G'`, or `s^2 ∈ G'`
    (finite or infinite, ALL girths `g ≥ 3`) with `C_4`, `C_8`, or `C_16`. -/
theorem metabelian_1inv_s2_in_abelian_normal_all_girths {G : Type*} [Group G] (SG : SymGenSet G)
    (A : Subgroup G) (hAnorm : ∀ g x, x ∈ A → g * x * g⁻¹ ∈ A)
    (hAcomm : ∀ x y, x ∈ A → y ∈ A → x * y = y * x)
    {t s : G} (htS : t ∈ SG.S) (hsS : s ∈ SG.S)
    (ht : t * t = 1) (hs2 : s * s ≠ 1) (hts : t ≠ s) (htsinv : t ≠ s⁻¹)
    (hmemA : t ∈ A ∨ s ∈ A ∨ s * s ∈ A) :
    HasPowerCycle (CayleyGraph SG) := by
  have hsinvS : s⁻¹ ∈ SG.S := SG.inv_mem hsS
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hs_ne_si : s ≠ s⁻¹ := fun h => hs2 (by rw [← h, mul_inv_cancel])
  rcases hmemA with htA | hsA | hs2A
  · exact involution_in_abelian_normal_1inv SG A hAnorm hAcomm htS hsS ht hts htsinv htA
  · exact element_in_abelian_normal_1inv SG A hAnorm hAcomm htS hsS ht hts htsinv hsA
  · by_cases htA : t ∈ A
    · exact involution_in_abelian_normal_1inv SG A hAnorm hAcomm htS hsS ht hts htsinv htA
    by_cases hsA : s ∈ A
    · exact element_in_abelian_normal_1inv SG A hAnorm hAcomm htS hsS ht hts htsinv hsA
    by_cases htsA : t * s ∈ A
    · have htsiA : t * s⁻¹ ∈ A := by
        have : t * s⁻¹ = (t * s) * (s * s)⁻¹ := by group
        rw [this]; exact A.mul_mem htsA (A.inv_mem hs2A)
      exact bipartite_abelian_three_step_all_girths SG A hAcomm htS hsS hsinvS ht htA hts htsinv hs_ne_si htsA htsiA
    · -- Now t ∉ A, s ∉ A, t * s ∉ A, s * s ∈ A!
      -- Close if s^4 = 1, t * s^2 * t = s^2, or t * s^2 * t = s⁻²!
      by_cases hs4 : s ^ 4 = 1
      · exact gen_order4_or_8_cycle SG hsS hs2 (Or.inl hs4)
      by_cases hts2_eq : t * (s * s) * t = s * s
      · -- s^2 is central in ⟨t, s⟩ => H = ⟨s^2, t * s⟩ is abelian!
        let H : Subgroup G := Subgroup.closure ({s * s, t * s} : Set G)
        have hcomm_gen : (s * s) * (t * s) = (t * s) * (s * s) := by
          have : t * (s * s) = (s * s) * t := by
            calc t * (s * s) = (t * (s * s) * t) * t := by rw [mul_assoc, ht, mul_one]
              _ = (s * s) * t := by rw [hts2_eq]
          calc (s * s) * (t * s) = ((s * s) * t) * s := by group
            _ = (t * (s * s)) * s := by rw [← this]
            _ = (t * s) * (s * s) := by group
        have hHcomm : ∀ u v, u ∈ H → v ∈ H → u * v = v * u := by
          intro u v hu hv
          induction hu using Subgroup.closure_induction with
          | mem p hp =>
            induction hv using Subgroup.closure_induction with
            | mem q hq =>
              rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
              · rfl
              · exact hcomm_gen
              · exact hcomm_gen.symm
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
        have htsH : t * s ∈ H := Subgroup.subset_closure (by simp)
        have htsiH : t * s⁻¹ ∈ H := by
          have : t * s⁻¹ = (t * s) * (s * s)⁻¹ := by group
          rw [this]; exact H.mul_mem htsH (H.inv_mem (Subgroup.subset_closure (by simp)))
        by_cases htH : t ∈ H
        · have hsH : s ∈ H := by
            have : s = t * (t * s) := by rw [← mul_assoc, ht, one_mul]
            rw [this]; exact H.mul_mem htH htsH
          exact comm_ts_c4 SG htS hsS ht hts htsinv (hHcomm t s htH hsH)
        · exact bipartite_abelian_three_step_all_girths SG H hHcomm htS hsS hsinvS ht htH hts htsinv hs_ne_si htsH htsiH
      by_cases hts2_inv : t * (s * s) * t = s⁻¹ * s⁻¹
      · exact ts2_inv_1inv_all_girths SG htS hsS ht hs2 hts htsinv hts2_inv
      -- Otherwise, W16_1inv = [s,s,s,s, t, s,s, t, s⁻¹,s⁻¹,s⁻¹,s⁻¹, t, s⁻¹,s⁻¹, t] is a SIMPLE C_16!
      let u : G := s * s
      let v : G := t * (s * s) * t
      have huA : u ∈ A := hs2A
      have hvA : v ∈ A := by have := hAnorm t (s * s) hs2A; rwa [htinv] at this
      have huv_comm : u * v = v * u := hAcomm u v huA hvA
      have hu2 : u * u ≠ 1 := fun h => hs4 (by
        have : s ^ 4 = u * u := by simp only [u, show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
        rw [this]; exact h)
      have hv_ne1 : v ≠ 1 := fun h => hs2 (by
        calc s * s = (t * t) * (s * s) * (t * t) := by rw [ht, one_mul, mul_one]
          _ = t * v * t := by simp only [v]; group
          _ = 1 := by rw [h, mul_one]; exact ht)
      have hvu_ne1 : v * u⁻¹ ≠ 1 := fun h => hts2_eq (mul_inv_eq_one.mp h)
      have hvu_ne1' : v * u ≠ 1 := fun h => hts2_inv (by
        have := eq_inv_of_mul_eq_one_left h
        simpa [u, v, mul_inv_rev] using this)
      have hvu2_ne : v ≠ u * u := fun h => by
        have h3 : u * u * u = 1 := by
          have hconj : t * v * t = t * (u * u) * t := congrArg (fun z => t * z * t) h
          have hLHS : t * v * t = u := by
            calc t * v * t = (t * t) * u * (t * t) := by simp only [v, u]; group
              _ = u := by rw [ht, one_mul, mul_one]
          have hRHS : t * (u * u) * t = u * u * u * u := by
            calc t * (u * u) * t = (t * u * t) * (t * u * t) := by
                   calc t * (u * u) * t = t * u * (t * t) * u * t := by rw [ht, mul_one]; group
                     _ = _ := by group
              _ = v * v := rfl
              _ = u * u * u * u := by rw [h]; group
          rw [hLHS, hRHS] at hconj
          exact mul_left_cancel (a := u) (by simpa [mul_assoc] using hconj.symm)
        apply hts2_inv
        show v = u⁻¹
        rw [h]; exact (inv_eq_of_mul_eq_one_left h3).symm
      have hvu2i_ne : v ≠ u⁻¹ * u⁻¹ := fun h => by
        have h3 : u * u * u = 1 := by
          have hvi : t * u⁻¹ * t = u * u := by
            have := congrArg Inv.inv h
            simp only [v, mul_inv_rev, htinv, inv_inv, mul_assoc] at this
            simpa [u, mul_inv_rev, mul_assoc] using this
          have hconj : t * v * t = t * (u⁻¹ * u⁻¹) * t := congrArg (fun z => t * z * t) h
          have hLHS : t * v * t = u := by
            calc t * v * t = (t * t) * u * (t * t) := by simp only [v, u]; group
              _ = u := by rw [ht, one_mul, mul_one]
          have hRHS : t * (u⁻¹ * u⁻¹) * t = u * u * u * u := by
            calc t * (u⁻¹ * u⁻¹) * t = (t * u⁻¹ * t) * (t * u⁻¹ * t) := by
                   calc t * (u⁻¹ * u⁻¹) * t = t * u⁻¹ * (t * t) * u⁻¹ * t := by rw [ht, mul_one]; group
                     _ = _ := by group
              _ = u * u * u * u := by rw [hvi]; group
          rw [hLHS, hRHS] at hconj
          exact mul_left_cancel (a := u) (by simpa [mul_assoc] using hconj.symm)
        apply hts2_eq
        show v = u
        rw [h]
        calc u⁻¹ * u⁻¹ = u⁻¹ * u⁻¹ * (u * u * u) := by rw [h3, mul_one]
          _ = u := by group
      -- Coset disjointness of A, s*A, t*A, t*s*A:
      have hdisj_A_s : ∀ a b : G, a ∈ A → b ∈ A → a ≠ b * s := fun a b ha hb hEq => hsA (by
        have : s = b⁻¹ * a := by rw [hEq, inv_mul_cancel_left]
        rw [this]; exact A.mul_mem (A.inv_mem hb) ha)
      have hdisj_A_t : ∀ a b : G, a ∈ A → b ∈ A → a ≠ b * t := fun a b ha hb hEq => htA (by
        have : t = b⁻¹ * a := by rw [hEq, inv_mul_cancel_left]
        rw [this]; exact A.mul_mem (A.inv_mem hb) ha)
      have hdisj_A_ts : ∀ a b : G, a ∈ A → b ∈ A → a ≠ b * (t * s) := fun a b ha hb hEq => htsA (by
        have : t * s = b⁻¹ * a := by rw [hEq, inv_mul_cancel_left]
        rw [this]; exact A.mul_mem (A.inv_mem hb) ha)
      have hdisj_s_t : ∀ a b : G, a ∈ A → b ∈ A → a * s ≠ b * t := fun a b ha hb hEq => htsA (by
        have hst : s * t ∈ A := by
          have : s * t = a⁻¹ * b := by
            calc s * t = a⁻¹ * (a * s) * t := by group
              _ = a⁻¹ * (b * t) * t := by rw [hEq]
              _ = a⁻¹ * b * (t * t) := by group
              _ = a⁻¹ * b := by rw [ht, mul_one]
          rw [this]; exact A.mul_mem (A.inv_mem ha) hb
        have htsi : t * s⁻¹ ∈ A := by
          have : (s * t)⁻¹ = t * s⁻¹ := by rw [mul_inv_rev, htinv]
          rw [← this]; exact A.inv_mem hst
        have : t * s = (t * s⁻¹) * (s * s) := by group
        rw [this]; exact A.mul_mem htsi hs2A)
      have hdisj_s_ts : ∀ a b : G, a ∈ A → b ∈ A → a * s ≠ b * (t * s) := fun a b ha hb hEq => htA (by
        have : t = b⁻¹ * a := by
          have h1 := mul_right_cancel (b := s) (by simpa [mul_assoc] using hEq)
          rw [h1, inv_mul_cancel_left]
        rw [this]; exact A.mul_mem (A.inv_mem hb) ha)
      have hdisj_t_ts : ∀ a b : G, a ∈ A → b ∈ A → a * t ≠ b * (t * s) := fun a b ha hb hEq => hsA (by
        have h1 : t * a⁻¹ * b * t = s⁻¹ := by
          have : b⁻¹ * a * t = t * s := by rw [mul_assoc, hEq, inv_mul_cancel_left]
          calc t * a⁻¹ * b * t = t * (b⁻¹ * a)⁻¹ * t := by group
            _ = t * (t * s * t)⁻¹ * t := by
                have : b⁻¹ * a = t * s * t := by
                  calc b⁻¹ * a = (b⁻¹ * a * t) * t := by rw [mul_assoc, ht, mul_one]
                    _ = t * s * t := by rw [this]
                rw [this]
            _ = s⁻¹ := by simp only [mul_inv_rev, htinv]; calc t * (t * s⁻¹ * t) * t = (t * t) * s⁻¹ * (t * t) := by group
                                                                _ = s⁻¹ := by rw [ht, one_mul, mul_one]
        have : s⁻¹ ∈ A := by
          rw [← h1]
          have := hAnorm t (a⁻¹ * b) (A.mul_mem (A.inv_mem ha) hb)
          rwa [htinv, mul_assoc] at this
        simpa using A.inv_mem this)
      -- Now build the explicit 16-cycle L16 = [1, s, u, u*s, u^2, u^2*t, u^2*t*s, u^2*v*t,
      --   u^2*v, u*v*s, u*v, v*s, v, v*t, v*t*s, t]!
      -- Wait: check steps of W16 = [s, s, s, s, t, s, s, t, s⁻¹, s⁻¹, s⁻¹, s⁻¹, t, s⁻¹, s⁻¹, t]:
      --  0: 1             (A)
      --  1: s             (A*s)
      --  2: u             (A)
      --  3: u*s           (A*s)
      --  4: u^2           (A)
      --  5: u^2*t         (A*t)
      --  6: u^2*(t*s)     (A*ts)
      --  7: u^2*v*t       (A*t)   [since u^2*t*s*s = u^2*(t*u*t)*t = u^2*v*t!]
      --  8: u^2*v         (A)
      --  9: u*v*s         (A*s)   [since u^2*v*s⁻¹ = u*v*u*s⁻¹ = u*v*s!]
      -- 10: u*v           (A)
      -- 11: v*s           (A*s)
      -- 12: v             (A)
      -- 13: v*t           (A*t)
      -- 14: t*s           (A*ts)  [since v*t*s⁻¹ = t*u*s⁻¹ = t*s!]
      -- 15: t             (A*t)   [since t*s*s⁻¹ = t!]
      let fA : ℤ × ℤ → G := fun p => u ^ p.1 * v ^ p.2
      have hfA_mem : ∀ p : ℤ × ℤ, fA p ∈ A := fun p =>
        A.mul_mem (A.zpow_mem huA p.1) (A.zpow_mem hvA p.2)
      have hfA_eq : ∀ p q : ℤ × ℤ, fA p = fA q → u ^ (p.1 - q.1) * v ^ (p.2 - q.2) = 1 := by
        intro ⟨i1, j1⟩ ⟨i2, j2⟩ hEq
        have hcom : ∀ a b : ℤ, u ^ a * v ^ b = v ^ b * u ^ a := fun a b =>
          hAcomm _ _ (A.zpow_mem huA a) (A.zpow_mem hvA b)
        calc u ^ (i1 - i2) * v ^ (j1 - j2)
            = u ^ i1 * u ^ (-i2) * (v ^ j1 * v ^ (-j2)) := by rw [zpow_sub, zpow_sub]; rfl
          _ = u ^ i1 * (u ^ (-i2) * v ^ j1) * v ^ (-j2) := by group
          _ = u ^ i1 * (v ^ j1 * u ^ (-i2)) * v ^ (-j2) := by rw [hcom (-i2) j1]
          _ = (u ^ i1 * v ^ j1) * (u ^ (-i2) * v ^ (-j2)) := by group
          _ = (u ^ i2 * v ^ j2) * (u ^ (-i2) * v ^ (-j2)) := by rw [hEq]
          _ = u ^ i2 * (v ^ j2 * u ^ (-i2)) * v ^ (-j2) := by group
          _ = u ^ i2 * (u ^ (-i2) * v ^ j2) * v ^ (-j2) := by rw [← hcom (-i2) j2]
          _ = (u ^ i2 * u ^ (-i2)) * (v ^ j2 * v ^ (-j2)) := by group
          _ = 1 := by rw [← zpow_add, ← zpow_add, add_neg_cancel, add_neg_cancel, zpow_zero, mul_one]
      have hfA_ne : ∀ p q : ℤ × ℤ, p ≠ q →
          (-2 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 2) → (-1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 1) →
          fA p ≠ fA q := by
        intro ⟨i1, j1⟩ ⟨i2, j2⟩ hne hi hj hEq
        have h1 := hfA_eq (i1, j1) (i2, j2) hEq
        have hd2 : j1 - j2 = -1 ∨ j1 - j2 = 0 ∨ j1 - j2 = 1 := by omega
        have hd1 : i1 - i2 = -2 ∨ i1 - i2 = -1 ∨ i1 - i2 = 0 ∨ i1 - i2 = 1 ∨ i1 - i2 = 2 := by omega
        rcases hd2 with h | h | h
        · rw [h, zpow_neg_one] at h1
          have hv_eq : v = u ^ (i1 - i2) := (mul_inv_eq_one.mp h1).symm
          rcases hd1 with hi' | hi' | hi' | hi' | hi'
          · exact hvu2i_ne (by rw [hv_eq, hi']; simp [zpow_neg, zpow_two, sq, mul_inv_rev])
          · exact hvu_ne1' (by rw [hv_eq, hi']; simp)
          · exact hv_ne1 (by rw [hv_eq, hi']; simp)
          · exact hvu_ne1 (by rw [hv_eq, hi']; simp)
          · exact hvu2_ne (by rw [hv_eq, hi']; simp [zpow_two, sq])
        · rw [h, zpow_zero, mul_one] at h1
          have hne_i : i1 - i2 ≠ 0 := fun hi0 => hne (Prod.ext (by omega) (by omega))
          rcases hd1 with hi' | hi' | hi' | hi' | hi'
          · exact hu2 (by rw [hi'] at h1; simpa [sq] using inv_eq_one.mp (by simpa [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg] using h1))
          · exact hs2 (by rw [hi'] at h1; simpa [u] using h1)
          · exact absurd hi' hne_i
          · exact hs2 (by rw [hi'] at h1; simpa [u] using h1)
          · exact hu2 (by rw [hi'] at h1; simpa [zpow_two, sq] using h1)
        · rw [h, zpow_one] at h1
          have hv_eq : v = u ^ (-(i1 - i2)) := by
            have := eq_inv_of_mul_eq_one_right h1; simpa [zpow_neg] using this
          rcases hd1 with hi' | hi' | hi' | hi' | hi'
          · exact hvu2_ne (by rw [hv_eq, hi']; simp [zpow_two, sq])
          · exact hvu_ne1 (by rw [hv_eq, hi']; simp)
          · exact hv_ne1 (by rw [hv_eq, hi']; simp)
          · exact hvu_ne1' (by rw [hv_eq, hi']; simp)
          · exact hvu2i_ne (by rw [hv_eq, hi']; simp [zpow_neg, zpow_two, sq, mul_inv_rev])
      let L16 : List G := [
        fA (0,0), fA (0,0) * s, fA (1,0), fA (1,0) * s,
        fA (2,0), fA (2,0) * t, fA (2,0) * (t * s), fA (2,1) * t,
        fA (2,1), fA (1,1) * s, fA (1,1), fA (0,1) * s,
        fA (0,1), fA (0,1) * t, fA (0,0) * (t * s), fA (0,0) * t
      ]
      have hnd16 : L16.Nodup := by
        have hpair : ∀ i j : ℕ, i < j → j < 16 → L16[i]'(by simp [L16]; omega) ≠ L16[j]'(by simp [L16]; omega) := by
          intro i j hij hj
          interval_cases i <;> interval_cases j <;> simp only [L16, List.getElem_cons_zero, List.getElem_cons_succ]
          all_goals
            first
            | exact hdisj_A_s _ _ (hfA_mem _) (hfA_mem _)
            | exact fun h => hdisj_A_s _ _ (hfA_mem _) (hfA_mem _) h.symm
            | exact hdisj_A_t _ _ (hfA_mem _) (hfA_mem _)
            | exact fun h => hdisj_A_t _ _ (hfA_mem _) (hfA_mem _) h.symm
            | exact hdisj_A_ts _ _ (hfA_mem _) (hfA_mem _)
            | exact fun h => hdisj_A_ts _ _ (hfA_mem _) (hfA_mem _) h.symm
            | exact hdisj_s_t _ _ (hfA_mem _) (hfA_mem _)
            | exact fun h => hdisj_s_t _ _ (hfA_mem _) (hfA_mem _) h.symm
            | exact hdisj_s_ts _ _ (hfA_mem _) (hfA_mem _)
            | exact fun h => hdisj_s_ts _ _ (hfA_mem _) (hfA_mem _) h.symm
            | exact hdisj_t_ts _ _ (hfA_mem _) (hfA_mem _)
            | exact fun h => hdisj_t_ts _ _ (hfA_mem _) (hfA_mem _) h.symm
            | (apply hfA_ne; decide; omega; omega)
            | (intro h; exact hfA_ne _ _ (by decide) (by omega) (by omega) (mul_right_cancel h))
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
        simp only [Fin.mk.injEq]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpair i j hlt (by simpa [L16] using hj) hEq
        · exact hpair j i hgt (by simpa [L16] using hi) hEq.symm
      have hfA_u : ∀ i j : ℤ, fA (i, j) * u = fA (i + 1, j) := fun i j => by
        simp only [fA]
        have hcom : v ^ j * u = u * v ^ j := hAcomm _ _ (A.zpow_mem hvA j) huA
        rw [mul_assoc, hcom, ← mul_assoc, ← zpow_add_one]
      have hfA_v : ∀ i j : ℤ, fA (i, j) * v = fA (i, j + 1) := fun i j => by
        simp only [fA, mul_assoc, ← zpow_add_one]
      have adj_s1 : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fA p) (fA p * s) := fun p => by
        show (fA p)⁻¹ * (fA p * s) ∈ SG.S; simpa using hsS
      have adj_s2 : ∀ i j : ℤ, (CayleyGraph SG).Adj (fA (i, j) * s) (fA (i + 1, j)) := fun i j => by
        show (fA (i, j) * s)⁻¹ * fA (i + 1, j) ∈ SG.S
        rw [← hfA_u i j]; simp only [u]
        have : (fA (i, j) * s)⁻¹ * (fA (i, j) * (s * s)) = s := by group
        rw [this]; exact hsS
      have adj_t1 : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fA p) (fA p * t) := fun p => by
        show (fA p)⁻¹ * (fA p * t) ∈ SG.S; simpa using htS
      have adj_t2 : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fA p * t) (fA p) := fun p =>
        (CayleyGraph SG).symm (adj_t1 p)
      have adj_ts1 : ∀ p : ℤ × ℤ, (CayleyGraph SG).Adj (fA p * t) (fA p * (t * s)) := fun p => by
        show (fA p * t)⁻¹ * (fA p * (t * s)) ∈ SG.S
        have : (fA p * t)⁻¹ * (fA p * (t * s)) = s := by group
        rw [this]; exact hsS
      have adj_ts2 : ∀ i j : ℤ, (CayleyGraph SG).Adj (fA (i, j) * (t * s)) (fA (i, j + 1) * t) := fun i j => by
        show (fA (i, j) * (t * s))⁻¹ * (fA (i, j + 1) * t) ∈ SG.S
        rw [← hfA_v i j]; simp only [v]
        have : (fA (i, j) * (t * s))⁻¹ * (fA (i, j) * (t * (s * s) * t) * t) = s := by
          calc (fA (i, j) * (t * s))⁻¹ * (fA (i, j) * (t * (s * s) * t) * t)
              = s⁻¹ * t⁻¹ * (t * s * s * (t * t)) := by group
            _ = s := by rw [ht, mul_one]; group
        rw [this]; exact hsS
      have hch16 : L16.IsChain (CayleyGraph SG).Adj := by
        simp only [L16, List.isChain_cons_cons, List.isChain_singleton, and_true]
        refine ⟨adj_s1 _, adj_s2 0 0, adj_s1 _, adj_s2 1 0,
          adj_t1 _, adj_ts1 _, adj_ts2 2 0, adj_t2 _,
          (CayleyGraph SG).symm (adj_s2 1 1), (CayleyGraph SG).symm (adj_s1 _),
          (CayleyGraph SG).symm (adj_s2 0 1), (CayleyGraph SG).symm (adj_s1 _),
          adj_t1 _, (CayleyGraph SG).symm (adj_ts2 0 0), (CayleyGraph SG).symm (adj_ts1 _)⟩
      have hwrap16 : (CayleyGraph SG).Adj (L16.getLast (by simp [L16])) (L16.head (by simp [L16])) := by
        simp only [L16, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
        exact adj_t2 (0, 0)
      exact ⟨SimpleCycle.ofList L16 (by simp [L16]) hnd16 hch16 (by simp [L16]) hwrap16,
        4, by omega, by simp [SimpleCycle.ofList, L16]⟩

/-- Theorem 15 (UNIFIED MASTER COROLLARY — Exponent-2-Abelianization Metabelian Closure):
    For EVERY metabelian group `G` (finite or infinite) whose abelianization has exponent dividing 2
    (`∀ g, g * g ∈ derivedSubgroup G`), EVERY cubic Cayley graph `Cay(G, S)` (both 3-involution
    and 1-involution!) contains a simple `C_4`, `C_8`, or `C_16` at ALL girths `g ≥ 3`. -/
theorem metabelian_exp2_abelianization_master_closure {G : Type*} [Group G]
    (hM : IsMetabelian G) (hexp2 : ∀ g : G, g * g ∈ derivedSubgroup G) (SG : SymGenSet G)
    (h3 : (∃ a b c : G, a ∈ SG.S ∧ b ∈ SG.S ∧ c ∈ SG.S ∧ a * a = 1 ∧ b * b = 1 ∧ c * c = 1 ∧
            a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
          (∃ t s : G, t ∈ SG.S ∧ s ∈ SG.S ∧ t * t = 1 ∧ s * s ≠ 1 ∧ t ≠ s ∧ t ≠ s⁻¹)) :
    HasPowerCycle (CayleyGraph SG) := by
  rcases h3 with ⟨a, b, c, haS, hbS, hcS, ha, hb, hc, hab, hac, hbc⟩ |
                 ⟨t, s, htS, hsS, ht, hs2, hts, htsinv⟩
  · exact metabelian_3inv_all_girths_unconditional hM SG haS hbS hcS ha hb hc hab hac hbc
  · exact metabelian_1inv_s2_in_abelian_normal_all_girths SG (derivedSubgroup G)
      derivedSubgroup_normal hM htS hsS ht hs2 hts htsinv (Or.inr (Or.inr (hexp2 s)))

/-! ### Part V: General Non-Cayley Graph Closures (Interval Expansion & Cubic Claw-Free `C_3`-Factors) -/

/-- Theorem 16 (Interval Power-of-Two Forcing):
    Every integer interval `[a, b]` with `2 ≤ a` and `2 * a ≤ b` contains `2^k` for some `k ≥ 2`. -/
theorem interval_contains_pow2 {a b : ℕ} (ha : 2 ≤ a) (hab : 2 * a ≤ b) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ b ∧ IsPowerOfTwo n := by
  have hex : ∃ k : ℕ, a ≤ 2 ^ k := ⟨a, Nat.le_of_lt (Nat.lt_two_pow_self)⟩
  let k := Nat.find hex
  have hk_ge : a ≤ 2 ^ k := Nat.find_spec hex
  have hk_ne0 : k ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hk_ge; omega
  by_cases ha2 : a = 2
  · exact ⟨4, by omega, by omega, 2, le_rfl, by norm_num⟩
  · have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have : k = 0 ∨ k = 1 := by omega
      rcases this with h0 | h1
      · exact hk_ne0 h0
      · rw [h1, pow_one] at hk_ge; omega
    have hprev : 2 ^ (k - 1) < a := by
      have hmin := Nat.find_min hex (m := k - 1) (by omega)
      omega
    have hk_le : 2 ^ k ≤ b := by
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        calc 2 ^ k = 2 ^ (k - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 * 2 ^ (k - 1) := by rw [pow_succ, mul_comm]
      omega
    exact ⟨2 ^ k, hk_ge, hk_le, k, hk_ge2, rfl⟩

/-- Theorem 17 (General Non-Cayley Interval-Expansion & Double-Blowup Closure):
    In ANY simple graph `G` (arbitrary, non-Cayley!), if `G` contains simple cycles realizing
    every length in `[L0, L0 + m]` with `2 ≤ L0 ≤ m` (in particular, any double triangle-blowup
    realizing `[4 * L, 9 * L]` for `L ≥ 3`), then `G` unconditionally satisfies `HasPowerCycle G`. -/
theorem interval_expansion_has_pow2 {V : Type*} {G : SimpleGraph V} {L0 m : ℕ}
    (hL0 : 2 ≤ L0) (hm : L0 ≤ m)
    (hreal : ∀ ℓ : ℕ, L0 ≤ ℓ → ℓ ≤ L0 + m → ∃ C : SimpleCycle G, C.verts.length = ℓ) :
    HasPowerCycle G := by
  obtain ⟨n, hlo, hhi, hpow⟩ := interval_contains_pow2 hL0 (by omega : 2 * L0 ≤ L0 + m)
  obtain ⟨C, hClen⟩ := hreal n hlo hhi
  exact ⟨C, hClen ▸ hpow⟩

/-- Theorem 18 (General Non-Cayley Cubic Claw-Free `C_3`-Factor Band Closure):
    For ANY simple graph `G` (such as a triangle-blowup `T(H)` of a simple cubic graph `H`),
    if a base cycle of length `L` expands to simple cycles of every length in `[2 * L, 3 * L]`
    and `L` lies in ANY power-of-two band `2 * L ≤ 2^k ≤ 3 * L` (with `k ≥ 2`, e.g. `L ∈ {3, 4, 6, 7, 8}`),
    then `G` unconditionally satisfies `HasPowerCycle G`. -/
theorem clawfree_c3_factor_band_has_pow2 {V : Type*} {G : SimpleGraph V} {L k : ℕ}
    (hk : 2 ≤ k) (hlo : 2 * L ≤ 2 ^ k) (hhi : 2 ^ k ≤ 3 * L)
    (hexpand : ∀ ℓ : ℕ, 2 * L ≤ ℓ → ℓ ≤ 3 * L → ∃ C : SimpleCycle G, C.verts.length = ℓ) :
    HasPowerCycle G := by
  obtain ⟨C, hClen⟩ := hexpand (2 ^ k) hlo hhi
  exact ⟨C, k, hk, hClen⟩

end E64Wave10Agent1
