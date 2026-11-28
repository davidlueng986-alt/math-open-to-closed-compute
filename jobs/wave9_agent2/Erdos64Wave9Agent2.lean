import Wave9A2Klein
import Wave9A2MetabelianA

namespace E64Wave9Agent2

/-- **Bipartite Metabelian Main Case** (covers BOTH full `ℤ₂³` AND Subcase 4a `s₀ s₁ ∈ N`):
    If `s₀, s₁, s₂` are 3 distinct involutions, `N ◁ Γ` is abelian containing all commutators,
    `s₀, s₁, s₂ ∉ N`, `s₀ s₂, s₁ s₂ ∉ N`, `s₀ s₁ s₂ ∉ N`, then `Cay(Γ, {s₀, s₁, s₂})` contains
    a simple `C₄`, `C₈`, or `C₁₆`! -/
theorem metabelian_bipartite_main_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (N : Subgroup Γ) [N.Normal]
    (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hNcomm : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N)
    (hs0N : s₀ ∉ N) (hs1N : s₁ ∉ N) (hs2N : s₂ ∉ N)
    (h02N : s₀ * s₂ ∉ N) (h12N : s₁ * s₂ ∉ N) (h012N : s₀ * s₁ * s₂ ∉ N) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have hs2i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2
  -- Eliminate C₄: (s₀ s₁)² = 1
  by_cases hc01 : s₀ * s₁ * s₀ * s₁ = 1
  · exact Or.inl (cayley_c4_of_comm_inv h1not (by simp) (by simp) h0 h1 h01 hc01)
  -- Eliminate (s₀ s₁ s₂)² = 1 -> Index-2 Abelian (Theorem 3)!
  by_cases hsq012 : (s₀ * s₁ * s₂) * (s₀ * s₁ * s₂) = 1
  · exact three_involutions_prod_sq_one_c4_c8_c16 h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12 hsq012
  -- Eliminate [s₂, s₀ s₁] = 1 -> Klein-by-ℤ₂ (Theorem 4)!
  by_cases hklein : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂
  · let H : Subgroup Γ := Subgroup.closure {s₀, s₁, s₂}
    let s₀H : H := ⟨s₀, Subgroup.subset_closure (by simp)⟩
    let s₁H : H := ⟨s₁, Subgroup.subset_closure (by simp)⟩
    let s₂H : H := ⟨s₂, Subgroup.subset_closure (by simp)⟩
    have h0H : s₀H * s₀H = 1 := Subtype.ext h0
    have h1H : s₁H * s₁H = 1 := Subtype.ext h1
    have h2H : s₂H * s₂H = 1 := Subtype.ext h2
    have hq_not_even : ∀ x : Γ,
        (x = s₀ ∨ x = s₁ ∨ x = s₂) →
        x ∉ N ∧ s₀ * s₁ * x ∉ N ∧ s₀ * s₂ * x ∉ N ∧ s₁ * s₂ * x ∉ N := by
      have hqcomm : ∀ a b : Γ, a * b ∈ N ↔ b * a ∈ N := by
        intro a b
        have hc : a * b * a⁻¹ * b⁻¹ ∈ N := hNcomm a b
        constructor <;> intro h
        · have : b * a = (a * b * a⁻¹ * b⁻¹)⁻¹ * (a * b) := by group
          rw [this]; exact N.mul_mem (N.inv_mem hc) h
        · have : a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          rw [this]; exact N.mul_mem hc h
      intro x hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨hs0N, ?_, ?_, ?_⟩
        · intro h; apply hs1N; have := (hqcomm (s₀ * s₁) s₀).mp h
          simpa [← mul_assoc, h0] using this
        · intro h; apply hs2N; have := (hqcomm (s₀ * s₂) s₀).mp h
          simpa [← mul_assoc, h0] using this
        · intro h; apply h012N; exact (hqcomm (s₁ * s₂) s₀).mp h
      · refine ⟨hs1N, ?_, ?_, ?_⟩
        · intro h; apply hs0N; simpa [mul_assoc, h1] using h
        · intro h; apply h012N
          have h' : s₀ * (s₂ * s₁) ∈ N := by simpa [mul_assoc] using h
          have h'' : s₀ * (s₁ * s₂) = (s₀ * (s₂ * s₁)) * (s₁ * s₂ * s₁⁻¹ * s₂⁻¹) := by
            simp only [hs1i, hs2i, mul_assoc]
            rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₂ s₂, h2, one_mul]
          have hc : s₁ * s₂ * s₁⁻¹ * s₂⁻¹ ∈ N := hNcomm s₁ s₂
          have : s₀ * s₁ * s₂ ∈ N := by rw [mul_assoc, h'']; exact N.mul_mem h' hc
          exact this
        · intro h; apply hs2N; have := (hqcomm (s₁ * s₂) s₁).mp h
          simpa [← mul_assoc, h1] using this
      · refine ⟨hs2N, h012N, ?_, ?_⟩
        · intro h; apply hs0N; simpa [mul_assoc, h2] using h
        · intro h; apply hs1N; simpa [mul_assoc, h2] using h
    let q0 : Γ ⧸ N := QuotientGroup.mk s₀
    let q1 : Γ ⧸ N := QuotientGroup.mk s₁
    let q2 : Γ ⧸ N := QuotientGroup.mk s₂
    have hq0sq : q0 * q0 = 1 := by rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
    have hq1sq : q1 * q1 = 1 := by rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
    have hq2sq : q2 * q2 = 1 := by rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
    have hqcomm : ∀ x y : Γ ⧸ N, x * y = y * x := by
      intro x y
      induction x using QuotientGroup.induction_on with | H a =>
      induction y using QuotientGroup.induction_on with | H b =>
      have hc : (QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) : Γ ⧸ N) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hNcomm a b)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hc
      have h1' := congr_arg (· * (QuotientGroup.mk b : Γ ⧸ N)) hc
      simp only [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h1'
      have h2' := congr_arg (· * (QuotientGroup.mk a : Γ ⧸ N)) h1'
      simp only [mul_assoc, inv_mul_cancel, mul_one] at h2'
      exact h2'
    let Eset : Set (Γ ⧸ N) := {1, q0 * q1, q0 * q2, q1 * q2}
    have hE_mul : ∀ x ∈ Eset, ∀ y ∈ Eset, x * y ∈ Eset := by
      intro x hx y hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · left; simp
      · right; left; simp
      · right; right; left; simp
      · right; right; right; simp
      · right; left; simp
      · left; rw [mul_assoc, ← mul_assoc q1, hqcomm q1 q0, mul_assoc, hq1sq, mul_one, hq0sq]
      · right; right; right
        calc q0 * q1 * (q0 * q2) = q0 * (q1 * q0) * q2 := by simp only [mul_assoc]
          _ = q0 * (q0 * q1) * q2 := by rw [hqcomm q1 q0]
          _ = (q0 * q0) * q1 * q2 := by simp only [mul_assoc]
          _ = q1 * q2 := by rw [hq0sq, one_mul]
      · right; right; left
        calc q0 * q1 * (q1 * q2) = q0 * (q1 * q1) * q2 := by simp only [mul_assoc]
          _ = q0 * q2 := by rw [hq1sq, mul_one]
      · right; right; left; simp
      · right; right; right
        calc q0 * q2 * (q0 * q1) = q0 * (q2 * q0) * q1 := by simp only [mul_assoc]
          _ = q0 * (q0 * q2) * q1 := by rw [hqcomm q2 q0]
          _ = (q0 * q0) * (q2 * q1) := by simp only [mul_assoc]
          _ = q1 * q2 := by rw [hq0sq, one_mul, hqcomm q2 q1]
      · left; rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q0, mul_assoc, hq2sq, mul_one, hq0sq]
      · right; left
        calc q0 * q2 * (q1 * q2) = q0 * q1 * (q2 * q2) := by
              rw [mul_assoc, ← mul_assoc q2 q1, hqcomm q2 q1, mul_assoc, mul_assoc]
          _ = q0 * q1 := by rw [hq2sq, mul_one]
      · right; right; right; simp
      · right; right; left
        calc q1 * q2 * (q0 * q1) = q0 * q2 * (q1 * q1) := by
              rw [hqcomm (q1 * q2), mul_assoc, ← mul_assoc q1, hqcomm q1 q2, mul_assoc]
              simp only [mul_assoc]
          _ = q0 * q2 := by rw [hq1sq, mul_one]
      · right; left
        calc q1 * q2 * (q0 * q2) = q1 * q0 * (q2 * q2) := by
              rw [mul_assoc, ← mul_assoc q2 q0, hqcomm q2 q0, mul_assoc, mul_assoc]
          _ = q0 * q1 := by rw [hq2sq, mul_one, hqcomm q1 q0]
      · left; rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q1, mul_assoc, hq2sq, mul_one, hq1sq]
    have hE_inv : ∀ x ∈ Eset, x⁻¹ ∈ Eset := by
      intro x hx
      have hsq : x * x = 1 := by
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · rw [mul_assoc, ← mul_assoc q1, hqcomm q1 q0, mul_assoc, hq1sq, mul_one, hq0sq]
        · rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q0, mul_assoc, hq2sq, mul_one, hq0sq]
        · rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q1, mul_assoc, hq2sq, mul_one, hq1sq]
      rw [inv_eq_of_mul_eq_one_right hsq]; exact hx
    have hq_not_E : ∀ x : Γ, (x = s₀ ∨ x = s₁ ∨ x = s₂) → (QuotientGroup.mk x : Γ ⧸ N) ∉ Eset := by
      intro x hx hmem
      have hne := hq_not_even x hx
      rcases hmem with h | h | h | h
      · exact hne.1 ((QuotientGroup.eq_one_iff x).mp h)
      · exact hne.2.1 ((QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h]
          rw [mul_assoc, ← mul_assoc q1, hqcomm q1 q0, mul_assoc, hq1sq, mul_one, hq0sq]))
      · exact hne.2.2.1 ((QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h]
          rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q0, mul_assoc, hq2sq, mul_one, hq0sq]))
      · exact hne.2.2.2 ((QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h]
          rw [mul_assoc, ← mul_assoc q2, hqcomm q2 q1, mul_assoc, hq2sq, mul_one, hq1sq]))
    have hH_dich : ∀ g : H, (QuotientGroup.mk g.1 : Γ ⧸ N) ∈ Eset ∨
        q0 * QuotientGroup.mk g.1 ∈ Eset := by
      intro ⟨g, hg⟩
      refine Subgroup.closure_induction
        (p := fun g _ => (QuotientGroup.mk g : Γ ⧸ N) ∈ Eset ∨ q0 * QuotientGroup.mk g ∈ Eset)
        ?_ ?_ ?_ ?_ hg
      · intro a ha
        rcases ha with rfl | rfl | rfl
        · right; left; exact hq0sq
        · right; right; left; rfl
        · right; right; right; left; rfl
      · left; left; exact QuotientGroup.mk_one
      · intro a b _ _ iha ihb
        rw [QuotientGroup.mk_mul]
        rcases iha with ha | ha <;> rcases ihb with hb | hb
        · left; exact hE_mul _ ha _ hb
        · right; rw [← mul_assoc, hqcomm q0, mul_assoc]; exact hE_mul _ ha _ hb
        · right; rw [← mul_assoc]; exact hE_mul _ ha _ hb
        · left
          have : (QuotientGroup.mk a : Γ ⧸ N) * QuotientGroup.mk b =
                 (q0 * QuotientGroup.mk a) * (q0 * QuotientGroup.mk b) := by
            rw [mul_assoc, ← mul_assoc (QuotientGroup.mk a) q0, hqcomm _ q0, ← mul_assoc, hq0sq, one_mul]
          rw [this]; exact hE_mul _ ha _ hb
      · intro a _ iha
        rw [QuotientGroup.mk_inv]
        rcases iha with ha | ha
        · left; exact hE_inv _ ha
        · right
          have : q0 * (QuotientGroup.mk a : Γ ⧸ N)⁻¹ = (q0 * QuotientGroup.mk a)⁻¹ := by
            rw [mul_inv_rev, hqcomm, inv_eq_of_mul_eq_one_right hq0sq]
          rw [this]; exact hE_inv _ ha
    classical
    let φ : H →* ℤˣ :=
      { toFun := fun g => if (QuotientGroup.mk g.1 : Γ ⧸ N) ∈ Eset then 1 else -1
        map_one' := by simp [Eset]
        map_mul' := by
          intro x y
          simp only [Subgroup.coe_mul, QuotientGroup.mk_mul]
          by_cases hx : (QuotientGroup.mk x.1 : Γ ⧸ N) ∈ Eset <;>
          by_cases hy : (QuotientGroup.mk y.1 : Γ ⧸ N) ∈ Eset
          · simp [hx, hy, hE_mul _ hx _ hy]
          · have hxy : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 ∉ Eset := fun h => hy (by
              have := hE_mul _ (hE_inv _ hx) _ h; simpa [← mul_assoc] using this)
            simp [hx, hy, hxy]
          · have hxy : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 ∉ Eset := fun h => hx (by
              have := hE_mul _ h _ (hE_inv _ hy); simpa [mul_assoc] using this)
            simp [hx, hy, hxy]
          · have hx' : q0 * QuotientGroup.mk x.1 ∈ Eset := (hH_dich x).resolve_left hx
            have hy' : q0 * QuotientGroup.mk y.1 ∈ Eset := (hH_dich y).resolve_left hy
            have hxy : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 ∈ Eset := by
              have : (QuotientGroup.mk x.1 : Γ ⧸ N) * QuotientGroup.mk y.1 =
                     (q0 * QuotientGroup.mk x.1) * (q0 * QuotientGroup.mk y.1) := by
                rw [mul_assoc, ← mul_assoc (QuotientGroup.mk x.1) q0, hqcomm _ q0, ← mul_assoc, hq0sq, one_mul]
              rw [this]; exact hE_mul _ hx' _ hy'
            simp [hx, hy, hxy] }
    have hφ0 : φ s₀H = -1 := by simp [φ, hq_not_E s₀ (Or.inl rfl)]
    have hφ1 : φ s₁H = -1 := by simp [φ, hq_not_E s₁ (Or.inr (Or.inl rfl))]
    have hφ2 : φ s₂H = -1 := by simp [φ, hq_not_E s₂ (Or.inr (Or.inr rfl))]
    have hresH := klein_by_z2_bipartite_c4_c8_c16 h0H h1H h2H
      (fun h => h0ne1 (congr_arg Subtype.val h))
      (fun h => h1ne1 (congr_arg Subtype.val h))
      (fun h => h2ne1 (congr_arg Subtype.val h))
      (fun h => h01 (congr_arg Subtype.val h))
      (fun h => h02 (congr_arg Subtype.val h))
      (fun h => h12 (congr_arg Subtype.val h))
      (Subtype.ext hklein) φ hφ0 hφ1 hφ2
    have hpush : ∀ {L : ℕ},
        HasSimpleCycleOfLen (cayleyGraph H {s₀H, s₁H, s₂H} (three_inv_sym h0H h1H h2H)) L →
        HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) L := by
      intro L ⟨hL, f, hinj, hadj⟩
      refine ⟨hL, Subtype.val ∘ f, Subtype.val_injective.comp hinj, fun i => ?_⟩
      rcases hadj i with ⟨hne, hmem⟩
      refine ⟨fun h => hne (Subtype.val_injective h), ?_⟩
      rcases hmem with h | h | h
      · left; exact congr_arg Subtype.val h
      · right; left; exact congr_arg Subtype.val h
      · right; right; exact congr_arg Subtype.val h
    rcases hresH with h4 | h8 | h16
    · exact Or.inl (hpush h4)
    · exact Or.inr (Or.inl (hpush h8))
    · exact Or.inr (Or.inr (hpush h16))
  -- Main case: neither (s₀s₁)²=1, nor (s₀s₁s₂)²=1, nor [s₂, s₀s₁]=1!
  have hq0ne : (QuotientGroup.mk s₀ : Γ ⧸ N) ≠ 1 := fun h => hs0N ((QuotientGroup.eq_one_iff _).mp h)
  have hq1ne : (QuotientGroup.mk s₁ : Γ ⧸ N) ≠ 1 := fun h => hs1N ((QuotientGroup.eq_one_iff _).mp h)
  have hq2ne : (QuotientGroup.mk s₂ : Γ ⧸ N) ≠ 1 := fun h => hs2N ((QuotientGroup.eq_one_iff _).mp h)
  have hq02ne : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₂ ≠ 1 := fun h =>
    h02N ((QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_mul] using h))
  have hq12ne : (QuotientGroup.mk s₁ : Γ ⧸ N) * QuotientGroup.mk s₂ ≠ 1 := fun h =>
    h12N ((QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_mul] using h))
  have hq012ne : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ * QuotientGroup.mk s₂ ≠ 1 := fun h =>
    h012N ((QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_mul] using h))
  have hpar_ne1 : ∀ u : List (Fin 3),
      wordParity u ≠ (false, false, false) → wordParity u ≠ (true, true, false) →
      evalW s₀ s₁ s₂ u ≠ 1 := by
    intro u hp0 hp1
    apply evalW_ne_one_of_mk_ne_one N u
    rw [mk_evalW_eq_parity h0 h1 h2 N hNcomm u]
    rcases hwp : wordParity u with ⟨a, b, c⟩
    rw [hwp] at hp0 hp1
    cases a <;> cases b <;> cases c
    · exact absurd rfl hp0
    · simpa using hq2ne
    · simpa using hq1ne
    · simpa using hq12ne
    · simpa using hq0ne
    · simpa using hq02ne
    · exact absurd rfl hp1
    · simpa using hq012ne
  -- Non-identity facts for all distance-2, 4, 6 subwords of w16 = 0101201210102102:
  have h_not_01 : s₀ * s₁ ≠ 1 := fun h => h01 (by rw [← hs1i]; exact eq_inv_of_mul_eq_one_left h)
  have h_not_10 : s₁ * s₀ ≠ 1 := fun h => h01 (by rw [← hs0i]; exact (eq_inv_of_mul_eq_one_left h).symm)
  have h_not_1010 : s₁ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc01 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, mul_assoc] using this)
  have h_not_201012 : s₂ * s₀ * s₁ * s₀ * s₁ * s₂ ≠ 1 := fun h => hc01 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  have h_not_210102 : s₂ * s₁ * s₀ * s₁ * s₀ * s₂ ≠ 1 := fun h => h_not_1010 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  have h_not_201210 : s₂ * s₀ * s₁ * s₂ * s₁ * s₀ ≠ 1 := fun h => hklein (by
    have h1' := congr_arg (· * (s₀ * s₁ * s₂)) h
    simp only [mul_assoc, h0, h1, h2, mul_one, one_mul] at h1'
    rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₂ s₂, h2, one_mul] at h1'
    simpa [mul_assoc] using h1')
  have h_not_210201 : s₂ * s₁ * s₀ * s₂ * s₀ * s₁ ≠ 1 := fun h => h_not_201210 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have h_not_102102 : s₁ * s₀ * s₂ * s₁ * s₀ * s₂ ≠ 1 := fun h => hsq012 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have h_not_021020 : s₀ * s₂ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => h_not_10 (by
    have h1' := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at h1'
    rw [← mul_assoc s₀ s₀, h0, one_mul] at h1'
    have h2' := congr_arg (fun z => s₂ * z * s₂) h1'
    simp only [mul_assoc, h2, mul_one, one_mul] at h2'
    rw [← mul_assoc s₂ s₂, h2, one_mul] at h2'; exact h2')
  have h_not_120121 : s₁ * s₂ * s₀ * s₁ * s₂ * s₁ ≠ 1 := fun h => h_not_01 (by
    have h1' := congr_arg (fun z => s₁ * z * s₁) h
    simp only [mul_assoc, h1, mul_one, one_mul] at h1'
    rw [← mul_assoc s₁ s₁, h1, one_mul] at h1'
    have h2' := congr_arg (fun z => s₂ * z * s₂) h1'
    simp only [mul_assoc, h2, mul_one, one_mul] at h2'
    rw [← mul_assoc s₂ s₂, h2, one_mul] at h2'; exact h2')
  let w16 : List (Fin 3) := [0, 1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 0, 2, 1, 0, 2]
  have hw16_eq1 : evalW s₀ s₁ s₂ w16 = 1 := by
    set x := s₀ * s₁ * s₀ * s₁
    set y := s₂ * s₀ * s₁ * s₂ * s₁ * s₀
    have hxN : x ∈ N := by have := hNcomm s₀ s₁; rwa [hs0i, hs1i] at this
    have hyN : y ∈ N := by
      have := hNcomm s₂ (s₀ * s₁)
      simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this
    have hxy : x * y = y * x := hNab x hxN y hyN
    have hxi : x⁻¹ = s₁ * s₀ * s₁ * s₀ := by simp [x, mul_inv_rev, hs0i, hs1i, mul_assoc]
    have hyi : y⁻¹ = s₀ * s₁ * s₂ * s₁ * s₀ * s₂ := by simp [y, mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc]
    have h1' : s₂ * s₀ * s₁ * s₂ = y * (s₀ * s₁) := by
      simp only [y, mul_assoc]; rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₁ s₁, h1, one_mul]
    have h2' : s₂ * s₁ * s₀ * s₂ = (s₁ * s₀) * y⁻¹ := by
      simp only [hyi, mul_assoc]; rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₁ s₁, h1, one_mul]
    have h3' : (s₀ * s₁) * x⁻¹ * (s₁ * s₀) = x⁻¹ := by
      simp only [hxi, mul_assoc]; rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₀ s₀, h0, one_mul]
    have hprod : x * (s₂ * s₀ * s₁ * s₂) * x⁻¹ * (s₂ * s₁ * s₀ * s₂) = 1 := by
      rw [h1', h2']
      calc x * (y * (s₀ * s₁)) * x⁻¹ * ((s₁ * s₀) * y⁻¹)
          = x * y * ((s₀ * s₁) * x⁻¹ * (s₁ * s₀)) * y⁻¹ := by simp only [mul_assoc]
        _ = x * y * x⁻¹ * y⁻¹ := by rw [h3']
        _ = y * x * x⁻¹ * y⁻¹ := by rw [hxy]
        _ = 1 := by group
    simpa [w16, evalW, x, hxi, mul_assoc] using hprod
  have hc8_of_sub : ∀ (k : Fin 8),
      evalW s₀ s₁ s₂ ((w16.drop k.val).take 8) = 1 →
      HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 := by
    intro k hk
    have hlen : ((w16.drop k.val).take 8).length = 8 := by
      fin_cases k <;> decide
    rw [← hlen]
    apply cayley_cycle_of_word h0 h1 h2 h1not ((w16.drop k.val).take 8) (by omega) hk
    intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
    all_goals first
      | (apply hpar_ne1 <;> decide)
      | (simpa [w16, evalW, mul_assoc] using h_not_01)
      | (simpa [w16, evalW, mul_assoc] using h_not_10)
      | (simpa [w16, evalW, mul_assoc] using hc01)
      | (simpa [w16, evalW, mul_assoc] using h_not_1010)
      | (simpa [w16, evalW, mul_assoc] using h_not_201012)
      | (simpa [w16, evalW, mul_assoc] using h_not_210102)
      | (simpa [w16, evalW, mul_assoc] using h_not_201210)
      | (simpa [w16, evalW, mul_assoc] using h_not_210201)
      | (simpa [w16, evalW, mul_assoc] using hsq012)
      | (simpa [w16, evalW, mul_assoc] using h_not_102102)
      | (simpa [w16, evalW, mul_assoc] using h_not_021020)
      | (simpa [w16, evalW, mul_assoc] using h_not_120121)
  by_cases hd8 : ∃ k : Fin 8, evalW s₀ s₁ s₂ ((w16.drop k.val).take 8) = 1
  · rcases hd8 with ⟨k, hk⟩
    exact Or.inr (Or.inl (hc8_of_sub k hk))
  push Not at hd8
  have hcomp_ne1 : ∀ (i j : Fin 16), i < j →
      evalW s₀ s₁ s₂ (w16.drop j.val ++ w16.take i.val) ≠ 1 →
      evalW s₀ s₁ s₂ ((w16.drop i.val).take (j.val - i.val)) ≠ 1 := by
    intro i j hlt hcomp hsub
    have hsplit : w16 = w16.take i.val ++ (w16.drop i.val).take (j.val - i.val) ++ w16.drop j.val := by
      rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hlt), List.take_append_drop]
    have h1' : evalW s₀ s₁ s₂ (w16.take i.val) * evalW s₀ s₁ s₂ (w16.drop j.val) = 1 := by
      have := congr_arg (evalW s₀ s₁ s₂) hsplit
      rw [hw16_eq1, evalW_append, evalW_append, hsub, mul_one] at this
      exact this.symm
    have h2' : evalW s₀ s₁ s₂ (w16.drop j.val ++ w16.take i.val) = 1 := by
      rw [evalW_append]
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right h1')
    exact hcomp h2'
  right; right
  apply cayley_cycle_of_word h0 h1 h2 h1not w16 (by decide) hw16_eq1
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
  all_goals first
    | (apply hpar_ne1 <;> decide)
    | (exact hd8 ⟨0, by omega⟩)
    | (exact hd8 ⟨1, by omega⟩)
    | (exact hd8 ⟨2, by omega⟩)
    | (exact hd8 ⟨3, by omega⟩)
    | (exact hd8 ⟨4, by omega⟩)
    | (exact hd8 ⟨5, by omega⟩)
    | (exact hd8 ⟨6, by omega⟩)
    | (exact hd8 ⟨7, by omega⟩)
    | (simpa [w16, evalW, mul_assoc] using h_not_01)
    | (simpa [w16, evalW, mul_assoc] using h_not_10)
    | (simpa [w16, evalW, mul_assoc] using hc01)
    | (simpa [w16, evalW, mul_assoc] using h_not_1010)
    | (simpa [w16, evalW, mul_assoc] using h_not_201012)
    | (simpa [w16, evalW, mul_assoc] using h_not_210102)
    | (simpa [w16, evalW, mul_assoc] using h_not_201210)
    | (simpa [w16, evalW, mul_assoc] using h_not_210201)
    | (simpa [w16, evalW, mul_assoc] using hsq012)
    | (simpa [w16, evalW, mul_assoc] using h_not_102102)
    | (simpa [w16, evalW, mul_assoc] using h_not_021020)
    | (simpa [w16, evalW, mul_assoc] using h_not_120121)
    | (apply hcomp_ne1 _ _ hij; first
        | (simpa [w16, evalW, mul_assoc] using h_not_01)
        | (simpa [w16, evalW, mul_assoc] using h_not_10)
        | (simpa [w16, evalW, mul_assoc] using hc01)
        | (simpa [w16, evalW, mul_assoc] using h_not_1010)
        | (simpa [w16, evalW, mul_assoc] using h_not_201012)
        | (simpa [w16, evalW, mul_assoc] using h_not_210102)
        | (simpa [w16, evalW, mul_assoc] using h_not_201210)
        | (simpa [w16, evalW, mul_assoc] using h_not_210201)
        | (simpa [w16, evalW, mul_assoc] using hsq012)
        | (simpa [w16, evalW, mul_assoc] using h_not_102102)
        | (simpa [w16, evalW, mul_assoc] using h_not_021020)
        | (simpa [w16, evalW, mul_assoc] using h_not_120121))

/-- Helper: Permuting the 3 involutions preserves `cayleyGraph Γ {s₀, s₁, s₂}`. -/
lemma cayley_three_inv_perm {Γ : Type*} [Group Γ] {a b c : Γ}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    {x y z : Γ} (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (hset : ({a, b, c} : Set Γ) = {x, y, z}) {L : ℕ}
    (h : HasSimpleCycleOfLen (cayleyGraph Γ {a, b, c} (three_inv_sym ha hb hc)) L) :
    HasSimpleCycleOfLen (cayleyGraph Γ {x, y, z} (three_inv_sym hx hy hz)) L := by
  rcases h with ⟨hL, f, hinj, hadj⟩
  refine ⟨hL, f, hinj, fun i => ?_⟩
  rcases hadj i with ⟨hne, hmem⟩
  exact ⟨hne, hset ▸ hmem⟩

/-- **MAIN THEOREM 5 (Complete Metabelian 3-Involution Theorem)**:
    For EVERY metabelian group `Γ` (finite or infinite, of ANY even or odd order!) and ANY
    3 distinct involutions `s₀, s₁, s₂ ∈ Γ`, the cubic Cayley graph `Cay(Γ, {s₀, s₁, s₂})`
    contains a simple cycle of length `4`, `8`, or `16`! -/
theorem metabelian_three_involutions_c4_c8_c16
    {Γ : Type*} [Group Γ] (hmeta : IsMetabelian Γ)
    {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  rcases hmeta with ⟨N, hN, hNab, hNcomm⟩
  have _ : N.Normal := hN
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  by_cases hs0N : s₀ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N hN hNab (by simp) (by simp) (by simp)
      h01 h02 h12 ⟨s₀, by simp, hs0N⟩ with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  by_cases hs1N : s₁ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N hN hNab (by simp) (by simp) (by simp)
      h01 h02 h12 ⟨s₁, by simp, hs1N⟩ with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  by_cases hs2N : s₂ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N hN hNab (by simp) (by simp) (by simp)
      h01 h02 h12 ⟨s₂, by simp, hs2N⟩ with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  by_cases h_two : (s₀ * s₁ ∈ N ∧ s₀ * s₂ ∈ N)
  · let H : Subgroup Γ := Subgroup.closure {s₀, s₁, s₂}
    let s₀H : H := ⟨s₀, Subgroup.subset_closure (by simp)⟩
    let s₁H : H := ⟨s₁, Subgroup.subset_closure (by simp)⟩
    let s₂H : H := ⟨s₂, Subgroup.subset_closure (by simp)⟩
    have h0H : s₀H * s₀H = 1 := Subtype.ext h0
    have h1H : s₁H * s₁H = 1 := Subtype.ext h1
    have h2H : s₂H * s₂H = 1 := Subtype.ext h2
    let NH : Subgroup H := N.comap H.subtype
    have hNHab : ∀ u ∈ NH, ∀ v ∈ NH, u * v = v * u := fun u hu v hv => Subtype.ext (hNab u.1 hu v.1 hv)
    have hcover : ∀ g : H, g ∈ NH ∨ s₀H * g ∈ NH := by
      intro ⟨g, hg⟩
      refine Subgroup.closure_induction
        (p := fun g hg => (⟨g, hg⟩ : H) ∈ NH ∨ s₀H * ⟨g, hg⟩ ∈ NH) ?_ ?_ ?_ ?_ hg
      · intro a ha
        rcases ha with rfl | rfl | rfl
        · right; show s₀ * s₀ ∈ N; rw [h0]; exact N.one_mem
        · right; exact h_two.1
        · right; exact h_two.2
      · left; exact NH.one_mem
      · intro a b ha hb iha ihb
        have hconj : ∀ u ∈ NH, s₀H * u * s₀H ∈ NH := fun u hu => by
          show s₀ * u.1 * s₀ ∈ N
          have := hN.conj_mem u.1 hu s₀
          rwa [inv_eq_of_mul_eq_one_right h0] at this
        rcases iha with haN | haN <;> rcases ihb with hbN | hbN
        · left; exact NH.mul_mem haN hbN
        · right; change s₀H * ((⟨a, ha⟩ : H) * ⟨b, hb⟩) ∈ NH
          have : s₀H * ((⟨a, ha⟩ : H) * ⟨b, hb⟩) = (s₀H * ⟨a, ha⟩ * s₀H) * (s₀H * ⟨b, hb⟩) := by
            simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul]
          rw [this]; exact NH.mul_mem (hconj _ haN) hbN
        · right; change s₀H * ((⟨a, ha⟩ : H) * ⟨b, hb⟩) ∈ NH
          rw [← mul_assoc]; exact NH.mul_mem haN hbN
        · left; change (⟨a, ha⟩ : H) * ⟨b, hb⟩ ∈ NH
          have : (⟨a, ha⟩ : H) * ⟨b, hb⟩ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H) * (s₀H * ⟨b, hb⟩) := by
            simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
          rw [this]; exact NH.mul_mem (hconj _ haN) hbN
      · intro a ha iha
        have hconj : ∀ u ∈ NH, s₀H * u * s₀H ∈ NH := fun u hu => by
          show s₀ * u.1 * s₀ ∈ N
          have := hN.conj_mem u.1 hu s₀
          rwa [inv_eq_of_mul_eq_one_right h0] at this
        rcases iha with haN | haN
        · left; exact NH.inv_mem haN
        · right; change s₀H * (⟨a, ha⟩ : H)⁻¹ ∈ NH
          have : s₀H * (⟨a, ha⟩ : H)⁻¹ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H)⁻¹ := by
            simp only [mul_inv_rev, inv_eq_of_mul_eq_one_right h0H, mul_assoc, h0H, mul_one]
          rw [this]; exact NH.inv_mem (hconj _ haN)
    have hidx2 : ∀ u v : H, u ∉ NH → v ∉ NH → u * v ∈ NH := by
      intro u v hu hv
      have hu' : s₀H * u ∈ NH := (hcover u).resolve_left hu
      have hv' : s₀H * v ∈ NH := (hcover v).resolve_left hv
      have hconj : s₀H * (s₀H * u) * s₀H ∈ NH := by
        show s₀ * (s₀ * u.1) * s₀ ∈ N
        have := hN.conj_mem (s₀ * u.1) hu' s₀
        rwa [inv_eq_of_mul_eq_one_right h0] at this
      have : u * v = (s₀H * (s₀H * u) * s₀H) * (s₀H * v) := by
        simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
      rw [this]; exact NH.mul_mem hconj hv'
    have h1notH : (1 : H) ∉ ({s₀H, s₁H, s₂H} : Set H) := by
      rintro (h | h | h)
      · exact h0ne1 (congr_arg Subtype.val h).symm
      · exact h1ne1 (congr_arg Subtype.val h).symm
      · exact h2ne1 (congr_arg Subtype.val h).symm
    have hresH := index2_abelian_cayley_c4_c8_c16 (hsym := three_inv_sym h0H h1H h2H)
      h1notH NH hNHab hidx2 (by simp) (by simp) (by simp)
      (fun h => h01 (congr_arg Subtype.val h))
      (fun h => h02 (congr_arg Subtype.val h))
      (fun h => h12 (congr_arg Subtype.val h))
    have hpush : ∀ {L : ℕ},
        HasSimpleCycleOfLen (cayleyGraph H {s₀H, s₁H, s₂H} (three_inv_sym h0H h1H h2H)) L →
        HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) L := by
      intro L ⟨hL, f, hinj, hadj⟩
      refine ⟨hL, Subtype.val ∘ f, Subtype.val_injective.comp hinj, fun i => ?_⟩
      rcases hadj i with ⟨hne, hmem⟩
      refine ⟨fun h => hne (Subtype.val_injective h), ?_⟩
      rcases hmem with h | h | h
      · left; exact congr_arg Subtype.val h
      · right; left; exact congr_arg Subtype.val h
      · right; right; exact congr_arg Subtype.val h
    rcases hresH with h4 | h8 | h16
    · exact Or.inl (hpush h4)
    · exact Or.inr (Or.inl (hpush h8))
    · exact Or.inr (Or.inr (hpush h16))
  by_cases h012N : s₀ * s₁ * s₂ ∈ N
  · exact metabelian_subcase4b_c4_c8_c16 h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12 N hNab hNcomm
      hs0N hs1N hs2N h012N
  by_cases h02N : s₀ * s₂ ∈ N
  · have h01N : s₀ * s₁ ∉ N := fun h => h_two ⟨h, h02N⟩
    have h12N : s₁ * s₂ ∉ N := fun h => h01N (by
      have : s₀ * s₁ = (s₀ * s₂) * (s₁ * s₂)⁻¹ := by
        simp [mul_inv_rev, inv_eq_of_mul_eq_one_right h2, inv_eq_of_mul_eq_one_right h1, mul_assoc, h2]
      rw [this]; exact N.mul_mem h02N (N.inv_mem h))
    have h021N : s₀ * s₂ * s₁ ∉ N := fun h => h012N (by
      have hc : s₁ * s₂ * s₁⁻¹ * s₂⁻¹ ∈ N := hNcomm s₁ s₂
      have : s₀ * s₁ * s₂ = (s₀ * s₂ * s₁) * (s₁ * s₂ * s₁⁻¹ * s₂⁻¹) := by
        simp only [inv_eq_of_mul_eq_one_right h1, inv_eq_of_mul_eq_one_right h2, mul_assoc]
        rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₂ s₂, h2, one_mul]
      rw [this]; exact N.mul_mem h hc)
    have hres := metabelian_bipartite_main_c4_c8_c16 h0 h2 h1 h0ne1 h2ne1 h1ne1 h02 h01 h12.symm
      N hNab hNcomm hs0N hs2N hs1N h01N (by
        intro h; apply h12N; have := N.inv_mem h
        simpa [mul_inv_rev, inv_eq_of_mul_eq_one_right h1, inv_eq_of_mul_eq_one_right h2] using this) h021N
    have hset : ({s₀, s₂, s₁} : Set Γ) = {s₀, s₁, s₂} := by ext x; simp [or_comm, or_left_comm]
    rcases hres with h4 | h8 | h16
    · exact Or.inl (cayley_three_inv_perm h0 h2 h1 h0 h1 h2 hset h4)
    · exact Or.inr (Or.inl (cayley_three_inv_perm h0 h2 h1 h0 h1 h2 hset h8))
    · exact Or.inr (Or.inr (cayley_three_inv_perm h0 h2 h1 h0 h1 h2 hset h16))
  by_cases h12N : s₁ * s₂ ∈ N
  · have h01N : s₀ * s₁ ∉ N := fun h => h02N (by
      have : s₀ * s₂ = (s₀ * s₁) * (s₁ * s₂) := by simp [mul_assoc, ← mul_assoc s₁ s₁, h1]
      rw [this]; exact N.mul_mem h h12N)
    have h120N : s₁ * s₂ * s₀ ∉ N := fun h => h012N (by
      have := hN.conj_mem _ h s₀
      simpa [inv_eq_of_mul_eq_one_right h0, mul_assoc, h0] using this)
    have hres := metabelian_bipartite_main_c4_c8_c16 h1 h2 h0 h1ne1 h2ne1 h0ne1 h12 h01.symm h02.symm
      N hNab hNcomm hs1N hs2N hs0N
      (by intro h; apply h01N; have := N.inv_mem h
          simpa [mul_inv_rev, inv_eq_of_mul_eq_one_right h0, inv_eq_of_mul_eq_one_right h1] using this)
      (by intro h; apply h02N; have := N.inv_mem h
          simpa [mul_inv_rev, inv_eq_of_mul_eq_one_right h0, inv_eq_of_mul_eq_one_right h2] using this)
      h120N
    have hset : ({s₁, s₂, s₀} : Set Γ) = {s₀, s₁, s₂} := by ext x; simp [or_comm, or_left_comm]
    rcases hres with h4 | h8 | h16
    · exact Or.inl (cayley_three_inv_perm h1 h2 h0 h0 h1 h2 hset h4)
    · exact Or.inr (Or.inl (cayley_three_inv_perm h1 h2 h0 h0 h1 h2 hset h8))
    · exact Or.inr (Or.inr (cayley_three_inv_perm h1 h2 h0 h0 h1 h2 hset h16))
  exact metabelian_bipartite_main_c4_c8_c16 h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12
    N hNab hNcomm hs0N hs1N hs2N h02N h12N h012N

/-- **Corollary 5a (Erdős–Gyárfás for ALL 3-Involution Metabelian Cayley Graphs)**. -/
theorem metabelian_three_involutions_eg
    {Γ : Type*} [Group Γ] (hmeta : IsMetabelian Γ)
    {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    HasPow2Cycle (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) :=
  hasPow2Cycle_of_c4_c8_c16
    (metabelian_three_involutions_c4_c8_c16 hmeta h0 h1 h2 h0ne1 h1ne1 h2ne1 h01 h02 h12)

/-- **Corollary 5b (Elementary-Abelian-2-by-Metabelian 3-Involution Theorem)**:
    For EVERY group `Γ` with a normal elementary abelian 2-subgroup `N ◁ Γ` such that `Γ ⧸ N` is
    metabelian, and ANY 3 distinct involutions `s₀, s₁, s₂ ∈ Γ`, `Cay(Γ, {s₀, s₁, s₂})` satisfies
    the Erdős–Gyárfás Conjecture (contains a simple `C₄`, `C₈`, `C₁₆`, or `C₃₂`)! -/
theorem elem2_by_metabelian_three_involutions_eg
    {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    (hN2 : ∀ x ∈ N, x * x = 1)
    (hQmeta : IsMetabelian (Γ ⧸ N))
    {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    HasPow2Cycle (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) := by
  have h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ) := by
    rintro (h | h | h)
    · exact h0ne1 h.symm
    · exact h1ne1 h.symm
    · exact h2ne1 h.symm
  have hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
    intro x hx y hy
    have hxy2 : (x * y) * (x * y) = 1 := hN2 (x * y) (N.mul_mem hx hy)
    have hx2 : x * x = 1 := hN2 x hx
    have hy2 : y * y = 1 := hN2 y hy
    have h := congr_arg (· * y) hxy2
    simp only [mul_assoc, hy2, mul_one, one_mul] at h
    have h' := congr_arg (· * x) h
    simp only [mul_assoc, hx2, mul_one] at h'
    exact h'
  by_cases hs0N : s₀ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N inferInstance hNab
      (by simp) (by simp) (by simp) h01 h02 h12 ⟨s₀, by simp, hs0N⟩ with h4 | h8
    · exact hasPow2Cycle_of_c4 h4
    · exact hasPow2Cycle_of_c8 h8
  by_cases hs1N : s₁ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N inferInstance hNab
      (by simp) (by simp) (by simp) h01 h02 h12 ⟨s₁, by simp, hs1N⟩ with h4 | h8
    · exact hasPow2Cycle_of_c4 h4
    · exact hasPow2Cycle_of_c8 h8
  by_cases hs2N : s₂ ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1not N inferInstance hNab
      (by simp) (by simp) (by simp) h01 h02 h12 ⟨s₂, by simp, hs2N⟩ with h4 | h8
    · exact hasPow2Cycle_of_c4 h4
    · exact hasPow2Cycle_of_c8 h8
  by_cases hc01 : s₀⁻¹ * s₁ ∈ N
  · exact hasPow2Cycle_of_c4 (normal_elem2_same_coset_c4 h1not N hN2 (by simp) (by simp) h01 hc01)
  by_cases hc02 : s₀⁻¹ * s₂ ∈ N
  · exact hasPow2Cycle_of_c4 (normal_elem2_same_coset_c4 h1not N hN2 (by simp) (by simp) h02 hc02)
  by_cases hc12 : s₁⁻¹ * s₂ ∈ N
  · exact hasPow2Cycle_of_c4 (normal_elem2_same_coset_c4 h1not N hN2 (by simp) (by simp) h12 hc12)
  let q0 : Γ ⧸ N := QuotientGroup.mk s₀
  let q1 : Γ ⧸ N := QuotientGroup.mk s₁
  let q2 : Γ ⧸ N := QuotientGroup.mk s₂
  have hq0 : q0 * q0 = 1 := by rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
  have hq1 : q1 * q1 = 1 := by rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
  have hq2 : q2 * q2 = 1 := by rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  have hq0ne : q0 ≠ 1 := fun h => hs0N ((QuotientGroup.eq_one_iff _).mp h)
  have hq1ne : q1 ≠ 1 := fun h => hs1N ((QuotientGroup.eq_one_iff _).mp h)
  have hq2ne : q2 ≠ 1 := fun h => hs2N ((QuotientGroup.eq_one_iff _).mp h)
  have hq01 : q0 ≠ q1 := fun h => hc01 ((QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, inv_mul_cancel]))
  have hq02 : q0 ≠ q2 := fun h => hc02 ((QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, inv_mul_cancel]))
  have hq12 : q1 ≠ q2 := fun h => hc12 ((QuotientGroup.eq_one_iff _).mp (by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, inv_mul_cancel]))
  have himg : (QuotientGroup.mk '' ({s₀, s₁, s₂} : Set Γ) : Set (Γ ⧸ N)) = {q0, q1, q2} := by
    ext x; simp [q0, q1, q2]
  have hsymQ : ∀ s ∈ (QuotientGroup.mk '' ({s₀, s₁, s₂} : Set Γ) : Set (Γ ⧸ N)),
      s⁻¹ ∈ (QuotientGroup.mk '' ({s₀, s₁, s₂} : Set Γ) : Set (Γ ⧸ N)) := by
    rw [himg]; exact three_inv_sym hq0 hq1 hq2
  have hQeg : HasPow2Cycle (cayleyGraph (Γ ⧸ N) {q0, q1, q2} (three_inv_sym hq0 hq1 hq2)) :=
    metabelian_three_involutions_eg hQmeta hq0 hq1 hq2 hq0ne hq1ne hq2ne hq01 hq02 hq12
  have hQeg' : HasPow2Cycle (cayleyGraph (Γ ⧸ N) (QuotientGroup.mk '' {s₀, s₁, s₂}) hsymQ) := by
    rcases hQeg with ⟨k, hk, hL, f, hinj, hadj⟩
    refine ⟨k, hk, hL, f, hinj, fun i => ?_⟩
    rcases hadj i with ⟨hne, hmem⟩
    exact ⟨hne, himg.symm ▸ hmem⟩
  exact normal_elem2_eg_lift h1not N hN2 hsymQ hQeg'

end E64Wave9Agent2
