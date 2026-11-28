import Wave9A2BiCayley

namespace E64Wave9Agent2

/-! ## Section 7: Theorem 5 — Complete Metabelian 3-Involution Theorem -/

/-- Helper: If `(s₀ * s₁ * s₂)^2 = 1` for 3 distinct involutions, then `⟨s₀ s₁, s₂ s₀⟩` is an
    abelian subgroup of index ≤ 2 in `⟨s₀, s₁, s₂⟩`, forcing `C₄`, `C₈`, or `C₁₆`. -/
theorem three_involutions_prod_sq_one_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (hsq : (s₀ * s₁ * s₂) * (s₀ * s₁ * s₂) = 1) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) 16 := by
  let H : Subgroup Γ := Subgroup.closure {s₀, s₁, s₂}
  let s₀H : H := ⟨s₀, Subgroup.subset_closure (by simp)⟩
  let s₁H : H := ⟨s₁, Subgroup.subset_closure (by simp)⟩
  let s₂H : H := ⟨s₂, Subgroup.subset_closure (by simp)⟩
  have h0H : s₀H * s₀H = 1 := Subtype.ext h0
  have h1H : s₁H * s₁H = 1 := Subtype.ext h1
  have h2H : s₂H * s₂H = 1 := Subtype.ext h2
  have hxy_comm : (s₀ * s₁) * (s₂ * s₀) = (s₂ * s₀) * (s₀ * s₁) := by
    have hmid : s₀ * s₁ * s₂ * s₀ = s₂ * s₁ := by
      calc s₀ * s₁ * s₂ * s₀ = s₀ * s₁ * s₂ * s₀ * (s₁ * s₂ * s₂ * s₁) := by
            simp only [mul_assoc, h2, mul_one, h1]
        _ = (s₀ * s₁ * s₂ * (s₀ * s₁ * s₂)) * (s₂ * s₁) := by simp only [mul_assoc]
        _ = s₂ * s₁ := by rw [hsq, one_mul]
    calc (s₀ * s₁) * (s₂ * s₀) = s₀ * s₁ * s₂ * s₀ := by simp only [mul_assoc]
      _ = s₂ * s₁ := hmid
      _ = s₂ * (s₀ * s₀) * s₁ := by rw [h0, mul_one]
      _ = (s₂ * s₀) * (s₀ * s₁) := by simp only [mul_assoc]
  let xH : H := s₀H * s₁H
  let yH : H := s₂H * s₀H
  let N : Subgroup H := Subgroup.closure {xH, yH}
  have hNab : ∀ u ∈ N, ∀ v ∈ N, u * v = v * u := by
    have hcommH : xH * yH = yH * xH := Subtype.ext hxy_comm
    intro u hu v hv
    refine Subgroup.closure_induction (p := fun u _ => u * v = v * u) ?_ ?_ ?_ ?_ hu
    · intro a ha
      refine Subgroup.closure_induction (p := fun v _ => a * v = v * a) ?_ ?_ ?_ ?_ hv
      · intro b hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact hcommH
        · exact hcommH.symm
        · rfl
      · simp
      · intro b c _ _ hb hc; rw [← mul_assoc, hb, mul_assoc, hc, ← mul_assoc]
      · intro b _ hb
        have := congr_arg (fun z => b⁻¹ * z * b⁻¹) hb
        simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at this
        exact this.symm
    · simp
    · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    · intro a _ ha
      have := congr_arg (fun z => a⁻¹ * z * a⁻¹) ha
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at this
      exact this.symm
  have hs0iH : s₀H⁻¹ = s₀H := inv_eq_of_mul_eq_one_right h0H
  have hs1iH : s₁H⁻¹ = s₁H := inv_eq_of_mul_eq_one_right h1H
  have hs2iH : s₂H⁻¹ = s₂H := inv_eq_of_mul_eq_one_right h2H
  have hs0_conj : ∀ u ∈ N, s₀H * u * s₀H ∈ N := by
    intro u hu
    refine Subgroup.closure_induction (p := fun u _ => s₀H * u * s₀H ∈ N) ?_ ?_ ?_ ?_ hu
    · intro a ha
      rcases ha with rfl | rfl
      · have : s₀H * xH * s₀H = xH⁻¹ := by
          simp only [xH, mul_inv_rev, hs0iH, hs1iH, ← mul_assoc, h0H, one_mul]
        rw [this]; exact N.inv_mem (Subgroup.subset_closure (by simp))
      · have : s₀H * yH * s₀H = yH⁻¹ := by
          simp only [yH, mul_inv_rev, hs0iH, hs2iH, mul_assoc, h0H, mul_one]
        rw [this]; exact N.inv_mem (Subgroup.subset_closure (by simp))
    · simp [h0H, N.one_mem]
    · intro a b _ _ ha hb
      have : s₀H * (a * b) * s₀H = (s₀H * a * s₀H) * (s₀H * b * s₀H) := by
        simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul]
      rw [this]; exact N.mul_mem ha hb
    · intro a _ ha
      have : s₀H * a⁻¹ * s₀H = (s₀H * a * s₀H)⁻¹ := by simp only [mul_inv_rev, hs0iH, mul_assoc]
      rw [this]; exact N.inv_mem ha
  have hcover : ∀ g : H, g ∈ N ∨ s₀H * g ∈ N := by
    intro ⟨g, hg⟩
    refine Subgroup.closure_induction (p := fun g hg => (⟨g, hg⟩ : H) ∈ N ∨ s₀H * ⟨g, hg⟩ ∈ N)
      ?_ ?_ ?_ ?_ hg
    · intro a ha
      rcases ha with rfl | rfl | rfl
      · right; change s₀H * s₀H ∈ N; rw [h0H]; exact N.one_mem
      · right; change s₀H * s₁H ∈ N; exact Subgroup.subset_closure (by simp [xH])
      · right; change s₀H * s₂H ∈ N
        have : s₀H * s₂H = yH⁻¹ := by simp [yH, mul_inv_rev, hs0iH, hs2iH]
        rw [this]; exact N.inv_mem (Subgroup.subset_closure (by simp))
    · left; exact N.one_mem
    · intro a b ha hb iha ihb
      rcases iha with haN | haN <;> rcases ihb with hbN | hbN
      · left; exact N.mul_mem haN hbN
      · right; change s₀H * ((⟨a, ha⟩ : H) * ⟨b, hb⟩) ∈ N
        have : s₀H * ((⟨a, ha⟩ : H) * ⟨b, hb⟩) = (s₀H * ⟨a, ha⟩ * s₀H) * (s₀H * ⟨b, hb⟩) := by
          simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul]
        rw [this]; exact N.mul_mem (hs0_conj _ haN) hbN
      · right; change s₀H * ((⟨a, ha⟩ : H) * ⟨b, hb⟩) ∈ N
        rw [← mul_assoc]; exact N.mul_mem haN hbN
      · left; change (⟨a, ha⟩ : H) * ⟨b, hb⟩ ∈ N
        have : (⟨a, ha⟩ : H) * ⟨b, hb⟩ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H) * (s₀H * ⟨b, hb⟩) := by
          simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
        rw [this]; exact N.mul_mem (hs0_conj _ haN) hbN
    · intro a ha iha
      rcases iha with haN | haN
      · left; exact N.inv_mem haN
      · right; change s₀H * (⟨a, ha⟩ : H)⁻¹ ∈ N
        have : s₀H * (⟨a, ha⟩ : H)⁻¹ = (s₀H * (s₀H * ⟨a, ha⟩) * s₀H)⁻¹ := by
          simp only [mul_inv_rev, hs0iH, mul_assoc, h0H, mul_one]
        rw [this]; exact N.inv_mem (hs0_conj _ haN)
  have hidx2 : ∀ u v : H, u ∉ N → v ∉ N → u * v ∈ N := by
    intro u v hu hv
    have hu' : s₀H * u ∈ N := (hcover u).resolve_left hu
    have hv' : s₀H * v ∈ N := (hcover v).resolve_left hv
    have : u * v = (s₀H * (s₀H * u) * s₀H) * (s₀H * v) := by
      simp only [mul_assoc]; rw [← mul_assoc s₀H s₀H, h0H, one_mul, ← mul_assoc s₀H s₀H, h0H, one_mul]
    rw [this]; exact N.mul_mem (hs0_conj _ hu') hv'
  have h1notH : (1 : H) ∉ ({s₀H, s₁H, s₂H} : Set H) := by
    rintro (h | h | h)
    · exact h0ne1 (congr_arg Subtype.val h).symm
    · exact h1ne1 (congr_arg Subtype.val h).symm
    · exact h2ne1 (congr_arg Subtype.val h).symm
  have hresH := index2_abelian_cayley_c4_c8_c16 (hsym := three_inv_sym h0H h1H h2H)
    h1notH N hNab hidx2 (by simp) (by simp) (by simp)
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

/-- Word evaluation in `Γ` for generators `s₀, s₁, s₂`. -/
def evalW {Γ : Type*} [Group Γ] (s₀ s₁ s₂ : Γ) : List (Fin 3) → Γ
  | [] => 1
  | c :: cs => (match c with | ⟨0, _⟩ => s₀ | ⟨1, _⟩ => s₁ | ⟨2, _⟩ => s₂) * evalW s₀ s₁ s₂ cs

lemma evalW_append {Γ : Type*} [Group Γ] (s₀ s₁ s₂ : Γ) (u v : List (Fin 3)) :
    evalW s₀ s₁ s₂ (u ++ v) = evalW s₀ s₁ s₂ u * evalW s₀ s₁ s₂ v := by
  induction u with
  | nil => simp [evalW]
  | cons c cs ih => simp [evalW, ih, mul_assoc]

/-- Parity vector `(p₀, p₁, p₂) : Bool × Bool × Bool` of a word in `Fin 3`. -/
def wordParity : List (Fin 3) → Bool × Bool × Bool
  | [] => (false, false, false)
  | c :: cs =>
    let (p0, p1, p2) := wordParity cs
    match c with
    | ⟨0, _⟩ => (!p0, p1, p2)
    | ⟨1, _⟩ => (p0, !p1, p2)
    | ⟨2, _⟩ => (p0, p1, !p2)

/-- Quotient image of `evalW s₀ s₁ s₂ w` in `Γ ⧸ N` (when `Γ ⧸ N` is abelian and `sᵢ² = 1`)
    depends ONLY on `wordParity w`! -/
lemma mk_evalW_eq_parity {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (N : Subgroup Γ) [N.Normal] (hNcomm : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N)
    (w : List (Fin 3)) :
    (QuotientGroup.mk (evalW s₀ s₁ s₂ w) : Γ ⧸ N) =
      (if (wordParity w).1 then QuotientGroup.mk s₀ else 1) *
      (if (wordParity w).2.1 then QuotientGroup.mk s₁ else 1) *
      (if (wordParity w).2.2 then QuotientGroup.mk s₂ else 1) := by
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
  have hq0 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₀ = 1 := by
    rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
  have hq1 : (QuotientGroup.mk s₁ : Γ ⧸ N) * QuotientGroup.mk s₁ = 1 := by
    rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
  have hq2 : (QuotientGroup.mk s₂ : Γ ⧸ N) * QuotientGroup.mk s₂ = 1 := by
    rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  induction w with
  | nil => simp [evalW, wordParity]
  | cons c cs ih =>
    rcases hwp : wordParity cs with ⟨p0, p1, p2⟩
    rw [hwp] at ih
    fin_cases c <;> simp only [evalW, wordParity, hwp, QuotientGroup.mk_mul, ih]
    · cases p0 <;> simp [hq0, ← mul_assoc]
    · cases p1
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [← mul_assoc, hqcomm (QuotientGroup.mk s₁), mul_assoc]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
        calc QuotientGroup.mk s₁ * ((if p0 then QuotientGroup.mk s₀ else 1) * QuotientGroup.mk s₁ *
              (if p2 then QuotientGroup.mk s₂ else 1))
            = (if p0 then QuotientGroup.mk s₀ else 1) * (QuotientGroup.mk s₁ * QuotientGroup.mk s₁) *
              (if p2 then QuotientGroup.mk s₂ else 1) := by
              rw [← mul_assoc, ← mul_assoc, hqcomm (QuotientGroup.mk s₁) (if p0 then _ else 1),
                  mul_assoc, mul_assoc]
          _ = (if p0 then QuotientGroup.mk s₀ else 1) * (if p2 then QuotientGroup.mk s₂ else 1) := by
              rw [hq1, mul_one]
    · cases p2
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [hqcomm (QuotientGroup.mk s₂)]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [hqcomm (QuotientGroup.mk s₂), mul_assoc, hq2, mul_one]

/-- Helper: Build a simple cycle of length `w.length` in `Cay(Γ, {s₀, s₁, s₂})` from a word `w`
    with `evalW s₀ s₁ s₂ w = 1` and distinct prefixes `evalW s₀ s₁ s₂ (w.take i)`. -/
lemma cayley_cycle_of_word {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ))
    (w : List (Fin 3)) (hL : 3 ≤ w.length)
    (hend : evalW s₀ s₁ s₂ w = 1)
    (hinj : ∀ i j : Fin w.length, i < j → evalW s₀ s₁ s₂ (w.drop i.val |>.take (j.val - i.val)) ≠ 1) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) w.length := by
  let f : Fin w.length → Γ := fun i => evalW s₀ s₁ s₂ (w.take i.val)
  apply cayley_cycle_of_seq h1not hL f
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : w.take j.val = w.take i.val ++ (w.drop i.val).take (j.val - i.val) := by
        rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      simp only [f] at hij
      rw [htake, evalW_append] at hij
      have h1' : evalW s₀ s₁ s₂ ((w.drop i.val).take (j.val - i.val)) = 1 := by
        simpa using (mul_left_cancel (by simpa [mul_one] using hij)).symm
      exact hinj i j hlt h1'
    · have htake : w.take i.val = w.take j.val ++ (w.drop j.val).take (i.val - j.val) := by
        rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hgt)]
      simp only [f] at hij
      rw [htake, evalW_append] at hij
      have h1' : evalW s₀ s₁ s₂ ((w.drop j.val).take (i.val - j.val)) = 1 := by
        simpa using (mul_left_cancel (by simpa [mul_one] using hij.symm)).symm
      exact hinj j i hgt h1'
  · intro i
    have hgen : ∀ c : Fin 3,
        (match c with | ⟨0, _⟩ => s₀ | ⟨1, _⟩ => s₁ | ⟨2, _⟩ => s₂) ∈ ({s₀, s₁, s₂} : Set Γ) := by
      intro c; fin_cases c <;> simp
    by_cases hi : i.val + 1 < w.length
    · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hi
      have htake : w.take (i.val + 1) = w.take i.val ++ [w[i.val]'i.isLt] := List.take_succ_eq_append_getElem i.isLt
      simp only [f, hmod, htake, evalW_append, inv_mul_cancel_left]
      simpa [evalW] using hgen (w[i.val]'i.isLt)
    · have hi_eq : i.val + 1 = w.length := by omega
      have hmod : (i.val + 1) % w.length = 0 := by rw [hi_eq, Nat.mod_self]
      have htake : w = w.take i.val ++ [w[i.val]'i.isLt] := by
        have := List.take_succ_eq_append_getElem i.isLt
        rw [hi_eq, List.take_length] at this; exact this
      have hprod : evalW s₀ s₁ s₂ (w.take i.val) *
                   (match w[i.val]'i.isLt with | ⟨0, _⟩ => s₀ | ⟨1, _⟩ => s₁ | ⟨2, _⟩ => s₂) = 1 := by
        have := congr_arg (evalW s₀ s₁ s₂) htake
        rw [hend, evalW_append] at this
        simpa [evalW] using this.symm
      simp only [f, hmod, List.take_zero, evalW, mul_one]
      rw [inv_eq_of_mul_eq_one_right hprod]
      exact hgen (w[i.val]'i.isLt)

/-- Helper: Subword `evalW u ≠ 1` if its parity `(p0, p1, p2)` maps to a non-trivial element of `Γ ⧸ N`. -/
lemma evalW_ne_one_of_mk_ne_one {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (N : Subgroup Γ) [N.Normal] (u : List (Fin 3))
    (h : (QuotientGroup.mk (evalW s₀ s₁ s₂ u) : Γ ⧸ N) ≠ 1) :
    evalW s₀ s₁ s₂ u ≠ 1 := fun h1 => h (by rw [h1, QuotientGroup.mk_one])

/-- **Subcase 4b**: `s₀ * s₁ * s₂ ∈ N`, with `s₀, s₁, s₂, s₀s₁, s₀s₂, s₁s₂ ∉ N` -> `C₄, C₈,` or `C₁₆`. -/
theorem metabelian_subcase4b_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (N : Subgroup Γ) [N.Normal]
    (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hNcomm : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N)
    (hs0N : s₀ ∉ N) (hs1N : s₁ ∉ N) (hs2N : s₂ ∉ N)
    (h012N : s₀ * s₁ * s₂ ∈ N) :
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
  -- Eliminate C₄-forcing relations: (s₀ s₁)² = 1, (s₀ s₂)² = 1, s₁ s₀ s₂ = 1
  by_cases hc01 : s₀ * s₁ * s₀ * s₁ = 1
  · exact Or.inl (cayley_c4_of_comm_inv h1not (by simp) (by simp) h0 h1 h01 hc01)
  by_cases hc02 : s₀ * s₂ * s₀ * s₂ = 1
  · exact Or.inl (cayley_c4_of_comm_inv h1not (by simp) (by simp) h0 h2 h02 hc02)
  by_cases ht102 : s₁ * s₀ * s₂ = 1
  · left
    have hs10 : s₁ * s₀ = s₂ := by
      have := congr_arg (· * s₂) ht102; simpa [mul_assoc, h2] using this
    have hc : s₁ * s₀ * s₁ * s₀ = 1 := by rw [mul_assoc, ← mul_assoc s₁ s₀, hs10, hs10, h2]
    exact cayley_c4_of_comm_inv h1not (by simp) (by simp) h1 h0 h01.symm hc
  -- Quotient facts in Γ ⧸ N: q0*q1*q2 = 1, and q0, q1, q2 ≠ 1
  have hq0ne : (QuotientGroup.mk s₀ : Γ ⧸ N) ≠ 1 := fun h => hs0N ((QuotientGroup.eq_one_iff _).mp h)
  have hq1ne : (QuotientGroup.mk s₁ : Γ ⧸ N) ≠ 1 := fun h => hs1N ((QuotientGroup.eq_one_iff _).mp h)
  have hq2ne : (QuotientGroup.mk s₂ : Γ ⧸ N) ≠ 1 := fun h => hs2N ((QuotientGroup.eq_one_iff _).mp h)
  have hq012 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ * QuotientGroup.mk s₂ = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact (QuotientGroup.eq_one_iff _).mpr h012N
  have hq0 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₀ = 1 := by
    rw [← QuotientGroup.mk_mul, h0, QuotientGroup.mk_one]
  have hq1 : (QuotientGroup.mk s₁ : Γ ⧸ N) * QuotientGroup.mk s₁ = 1 := by
    rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
  have hq2 : (QuotientGroup.mk s₂ : Γ ⧸ N) * QuotientGroup.mk s₂ = 1 := by
    rw [← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  -- Any word with parity ≠ (0,0,0) and ≠ (1,1,1) has evalW ≠ 1!
  have hpar_ne1 : ∀ u : List (Fin 3),
      wordParity u ≠ (false, false, false) → wordParity u ≠ (true, true, true) →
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
    · intro h
      have : (QuotientGroup.mk s₀ : Γ ⧸ N) = 1 := by
        have := congr_arg (QuotientGroup.mk s₀ * ·) h
        simpa [← mul_assoc, hq012] using this
      exact hq0ne this
    · simpa using hq0ne
    · intro h
      have : (QuotientGroup.mk s₁ : Γ ⧸ N) = 1 := by
        have h' : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₂ = 1 := by simpa using h
        have hq01 : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ = QuotientGroup.mk s₂ := by
          have := congr_arg (· * QuotientGroup.mk s₂) hq012
          simpa [mul_assoc, hq2] using this
        have := congr_arg (QuotientGroup.mk s₀ * ·) hq01
        simp only [← mul_assoc, hq0, one_mul] at this
        exact this.trans h'
      exact hq1ne this
    · intro h
      have : (QuotientGroup.mk s₂ : Γ ⧸ N) = 1 := by
        have h' : (QuotientGroup.mk s₀ : Γ ⧸ N) * QuotientGroup.mk s₁ = 1 := by simpa using h
        simpa [h'] using hq012
      exact hq2ne this
    · exact absurd rfl hp1
  -- Derived non-identity facts from hc01, hc02, ht102:
  have h_not_201 : s₂ * s₀ * s₁ ≠ 1 := fun h => ht102 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have h_not_01020 : s₀ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => ht102 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have h_not_02010 : s₀ * s₂ * s₀ * s₁ * s₀ ≠ 1 := fun h => h_not_201 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have h_not_1010 : s₁ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc01 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, mul_assoc] using this)
  have h_not_2020 : s₂ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc02 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs2i, mul_assoc] using this)
  have h_not_1010201 : s₁ * s₀ * s₁ * s₀ * s₂ * s₀ * s₁ ≠ 1 := fun h => h_not_01020 (by
    have := congr_arg (fun z => s₁ * z * s₁) h
    simp only [mul_assoc, h1, mul_one, one_mul] at this
    rw [← mul_assoc s₁ s₁, h1, one_mul] at this; exact this)
  have h_not_2010202 : s₂ * s₀ * s₁ * s₀ * s₂ * s₀ * s₂ ≠ 1 := fun h => h_not_01020 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  have h_not_1020101 : s₁ * s₀ * s₂ * s₀ * s₁ * s₀ * s₁ ≠ 1 := fun h => h_not_02010 (by
    have := congr_arg (fun z => s₁ * z * s₁) h
    simp only [mul_assoc, h1, mul_one, one_mul] at this
    rw [← mul_assoc s₁ s₁, h1, one_mul] at this; exact this)
  have h_not_2020102 : s₂ * s₀ * s₂ * s₀ * s₁ * s₀ * s₂ ≠ 1 := fun h => h_not_02010 (by
    have := congr_arg (fun z => s₂ * z * s₂) h
    simp only [mul_assoc, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul] at this; exact this)
  -- C₈ #1: 01020102 = 1
  by_cases hc8a : evalW s₀ s₁ s₂ [0, 1, 0, 2, 0, 1, 0, 2] = 1
  · right; left
    apply cayley_cycle_of_word h0 h1 h2 h1not [0, 1, 0, 2, 0, 1, 0, 2] (by decide) hc8a
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
    all_goals first
      | (apply hpar_ne1 <;> decide)
      | (simp [evalW, mul_assoc]; assumption)
      | (simpa [evalW, mul_assoc] using ht102)
      | (simpa [evalW, mul_assoc] using h_not_201)
      | (simpa [evalW, mul_assoc] using h_not_01020)
      | (simpa [evalW, mul_assoc] using h_not_02010)
  -- C₈ #2: 01020201 = 1
  by_cases hc8b : evalW s₀ s₁ s₂ [0, 1, 0, 2, 0, 2, 0, 1] = 1
  · right; left
    apply cayley_cycle_of_word h0 h1 h2 h1not [0, 1, 0, 2, 0, 2, 0, 1] (by decide) hc8b
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
    all_goals first
      | (apply hpar_ne1 <;> decide)
      | (simpa [evalW, mul_assoc] using hc01)
      | (simpa [evalW, mul_assoc] using hc02)
      | (simpa [evalW, mul_assoc] using h_not_1010)
      | (simpa [evalW, mul_assoc] using h_not_2020)
      | (simpa [evalW, mul_assoc] using ht102)
      | (simpa [evalW, mul_assoc] using h_not_201)
      | (simpa [evalW, mul_assoc] using h_not_01020)
      | (simpa [evalW, mul_assoc] using h_not_02010)
  -- Universal C₁₆: w16 = 0101020102020102!
  have h_comm01 : s₀ * s₁ * s₀ * s₁ ∈ N := by have := hNcomm s₀ s₁; rwa [hs0i, hs1i] at this
  have h_comm02 : s₀ * s₂ * s₀ * s₂ ∈ N := by have := hNcomm s₀ s₂; rwa [hs0i, hs2i] at this
  have h_201N : s₂ * s₀ * s₁ ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ h012N s₂
    simpa [hs2i, mul_assoc, h2] using this
  have h_102N : s₁ * s₀ * s₂ ∈ N := by
    have : (s₂ * s₀ * s₁)⁻¹ = s₁ * s₀ * s₂ := by simp [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc]
    rw [← this]; exact N.inv_mem h_201N
  have h_02010N : s₀ * s₂ * s₀ * s₁ * s₀ ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ h_201N s₀
    simpa [hs0i, mul_assoc] using this
  have h_2020N : s₂ * s₀ * s₂ * s₀ ∈ N := by
    have : (s₀ * s₂ * s₀ * s₂)⁻¹ = s₂ * s₀ * s₂ * s₀ := by simp [mul_inv_rev, hs0i, hs2i, mul_assoc]
    rw [← this]; exact N.inv_mem h_comm02
  have hw16_eq1 : evalW s₀ s₁ s₂ [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] = 1 := by
    set A := s₀ * s₁ * s₀ * s₁
    set B := s₀ * s₂ * s₀ * s₁ * s₀
    set C := s₂ * s₀ * s₂ * s₀
    set D := s₁ * s₀ * s₂
    have hBC : B * C = C * B := hNab B h_02010N C h_2020N
    have hBD : B * D = D * B := hNab B h_02010N D h_102N
    have hCD : C * D = D * C := hNab C h_2020N D h_102N
    have hAD : A * D = s₀ * s₁ * s₂ := by
      simp only [A, D, mul_assoc]
      rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₀ s₀, h0, one_mul]
    have hCB : C * B = s₂ * s₁ * s₀ := by
      simp only [C, B, mul_assoc]
      rw [← mul_assoc s₀ s₀, h0, one_mul, ← mul_assoc s₂ s₂, h2, one_mul, ← mul_assoc s₀ s₀, h0, one_mul]
    have hprod : A * B * C * D = 1 := by
      calc A * B * C * D = A * (B * C) * D := by simp only [mul_assoc]
        _ = A * (C * B) * D := by rw [hBC]
        _ = A * C * (B * D) := by simp only [mul_assoc]
        _ = A * C * (D * B) := by rw [hBD]
        _ = A * (C * D) * B := by simp only [mul_assoc]
        _ = A * (D * C) * B := by rw [hCD]
        _ = (A * D) * (C * B) := by simp only [mul_assoc]
        _ = (s₀ * s₁ * s₂) * (s₂ * s₁ * s₀) := by rw [hAD, hCB]
        _ = 1 := by
          simp only [mul_assoc]
          rw [← mul_assoc s₂ s₂, h2, one_mul, ← mul_assoc s₁ s₁, h1, one_mul, h0]
    simpa [evalW, A, B, C, D, mul_assoc] using hprod
  -- Note: for subwords of length > 8 of w16, use complement! (Since w16 = 1, subword = 1 iff complement = 1!)
  have hcomp_ne1 : ∀ (i j : Fin 16), i < j →
      evalW s₀ s₁ s₂ (([0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] : List (Fin 3)).drop j.val ++
                      ([0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] : List (Fin 3)).take i.val) ≠ 1 →
      evalW s₀ s₁ s₂ ((([0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2] : List (Fin 3)).drop i.val).take (j.val - i.val)) ≠ 1 := by
    intro i j hlt hcomp hsub
    let w : List (Fin 3) := [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2]
    have hsplit : w = w.take i.val ++ (w.drop i.val).take (j.val - i.val) ++ w.drop j.val := by
      rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hlt), List.take_append_drop]
    have h1' : evalW s₀ s₁ s₂ (w.take i.val) * evalW s₀ s₁ s₂ (w.drop j.val) = 1 := by
      have := congr_arg (evalW s₀ s₁ s₂) hsplit
      rw [hw16_eq1, evalW_append, evalW_append, hsub, mul_one] at this
      exact this.symm
    have h2' : evalW s₀ s₁ s₂ (w.drop j.val ++ w.take i.val) = 1 := by
      rw [evalW_append]
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right h1')
    exact hcomp h2'
  -- Cyclic shift / inverse variants of hc8a and hc8b:
  have hc8a' : s₀ * s₁ * s₀ * s₂ * s₀ * s₁ * s₀ * s₂ ≠ 1 := by simpa [evalW, mul_assoc] using hc8a
  have hc8a_rot : s₁ * s₀ * s₂ * s₀ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc8a' (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  have hc8a_inv : s₂ * s₀ * s₁ * s₀ * s₂ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc8a' (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have hc8a_rot2 : s₀ * s₂ * s₀ * s₁ * s₀ * s₂ * s₀ * s₁ ≠ 1 := fun h => hc8a_inv (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b' : s₀ * s₁ * s₀ * s₂ * s₀ * s₂ * s₀ * s₁ ≠ 1 := by simpa [evalW, mul_assoc] using hc8b
  have hc8b_rot : s₁ * s₀ * s₂ * s₀ * s₂ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc8b' (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  have hc8b_inv : s₁ * s₀ * s₁ * s₀ * s₂ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc8b' (by
    have := congr_arg (fun z => s₁ * s₀ * z * s₀ * s₁) h
    simp only [mul_assoc, h0, h1, mul_one, one_mul] at this
    rw [← mul_assoc s₁ s₁, h1, one_mul, ← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b_rot2 : s₀ * s₁ * s₀ * s₁ * s₀ * s₂ * s₀ * s₂ ≠ 1 := fun h => hc8b_inv (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this
    rw [← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b_rot3 : s₀ * s₂ * s₀ * s₂ * s₀ * s₁ * s₀ * s₁ ≠ 1 := fun h => hc8b_rot2 (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev, hs0i, hs1i, hs2i, mul_assoc] using this)
  have hc8b_rot4 : s₂ * s₀ * s₂ * s₀ * s₁ * s₀ * s₁ * s₀ ≠ 1 := fun h => hc8b_rot3 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  have hc8b_rot5 : s₀ * s₂ * s₀ * s₁ * s₀ * s₁ * s₀ * s₂ ≠ 1 := fun h => hc8b_rot3 (by
    have := congr_arg (fun z => s₀ * s₂ * z * s₂ * s₀) h
    simp only [mul_assoc, h0, h2, mul_one, one_mul] at this
    rw [← mul_assoc s₂ s₂, h2, one_mul, ← mul_assoc s₀ s₀, h0, one_mul] at this; exact this)
  have hc8b_rot6 : s₂ * s₀ * s₁ * s₀ * s₁ * s₀ * s₂ * s₀ ≠ 1 := fun h => hc8b_rot5 (by
    have := congr_arg (fun z => s₀ * z * s₀) h
    simp only [mul_assoc, h0, mul_one, one_mul] at this; exact this)
  right; right
  apply cayley_cycle_of_word h0 h1 h2 h1not [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2]
    (by decide) hw16_eq1
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
  all_goals first
    | (apply hpar_ne1 <;> decide)
    | (simpa [evalW, mul_assoc] using hc01)
    | (simpa [evalW, mul_assoc] using hc02)
    | (simpa [evalW, mul_assoc] using h_not_1010)
    | (simpa [evalW, mul_assoc] using h_not_2020)
    | (simpa [evalW, mul_assoc] using ht102)
    | (simpa [evalW, mul_assoc] using h_not_201)
    | (simpa [evalW, mul_assoc] using h_not_01020)
    | (simpa [evalW, mul_assoc] using h_not_02010)
    | (simpa [evalW, mul_assoc] using h_not_1010201)
    | (simpa [evalW, mul_assoc] using h_not_2010202)
    | (simpa [evalW, mul_assoc] using h_not_1020101)
    | (simpa [evalW, mul_assoc] using h_not_2020102)
    | (simpa [evalW, mul_assoc] using hc8a')
    | (simpa [evalW, mul_assoc] using hc8a_rot)
    | (simpa [evalW, mul_assoc] using hc8a_inv)
    | (simpa [evalW, mul_assoc] using hc8a_rot2)
    | (simpa [evalW, mul_assoc] using hc8b')
    | (simpa [evalW, mul_assoc] using hc8b_rot)
    | (simpa [evalW, mul_assoc] using hc8b_inv)
    | (simpa [evalW, mul_assoc] using hc8b_rot2)
    | (simpa [evalW, mul_assoc] using hc8b_rot3)
    | (simpa [evalW, mul_assoc] using hc8b_rot4)
    | (simpa [evalW, mul_assoc] using hc8b_rot5)
    | (simpa [evalW, mul_assoc] using hc8b_rot6)
    | (apply hcomp_ne1 _ _ hij; first
        | (simpa [evalW, mul_assoc] using hc01)
        | (simpa [evalW, mul_assoc] using hc02)
        | (simpa [evalW, mul_assoc] using h_not_1010)
        | (simpa [evalW, mul_assoc] using h_not_2020)
        | (simpa [evalW, mul_assoc] using ht102)
        | (simpa [evalW, mul_assoc] using h_not_201)
        | (simpa [evalW, mul_assoc] using h_not_01020)
        | (simpa [evalW, mul_assoc] using h_not_02010)
        | (simpa [evalW, mul_assoc] using h_not_1010201)
        | (simpa [evalW, mul_assoc] using h_not_2010202)
        | (simpa [evalW, mul_assoc] using h_not_1020101)
        | (simpa [evalW, mul_assoc] using h_not_2020102))

end E64Wave9Agent2
