import Wave9A2Core

namespace E64Wave9Agent2

/-! ## Section 6: Theorem 4 — Klein-Bottle-by-ℤ₂ Bipartite Theorem -/

abbrev KleinElem := ℤ × ℤ × Bool

def mulK (u v : KleinElem) : KleinElem :=
  let (i1, j1, e1) := u
  let (i2, j2, e2) := v
  let i2' := if e1 then -i2 else i2
  let j2' := if e1 then -j2 else j2
  let sgn : ℤ := if j1 % 2 = 0 then 1 else -1
  (i1 + sgn * i2', j1 + j2', xor e1 e2)

def invK (u : KleinElem) : KleinElem :=
  let (i, j, e) := u
  let sgn : ℤ := if j % 2 = 0 then 1 else -1
  if e then (sgn * i, j, true) else (-sgn * i, -j, false)

def genK (c : Fin 3) : KleinElem :=
  match c with
  | ⟨0, _⟩ => (0, 0, true)
  | ⟨1, _⟩ => (-1, 0, true)
  | ⟨2, _⟩ => (0, -1, true)

def evalK {Γ : Type*} [Group Γ] (s₀ s₁ s₂ : Γ) (u : KleinElem) : Γ :=
  (s₀ * s₁) ^ u.1 * (s₀ * s₂) ^ u.2.1 * (if u.2.2 then s₀ else 1)

lemma klein_conj_a {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) :
    (s₀ * s₂) * (s₀ * s₁) = (s₀ * s₁)⁻¹ * (s₀ * s₂) := by
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have habi : (s₀ * s₁)⁻¹ = s₁ * s₀ := by rw [mul_inv_rev, hs0i, hs1i]
  rw [habi]
  calc (s₀ * s₂) * (s₀ * s₁) = s₀ * (s₂ * (s₀ * s₁)) := by rw [mul_assoc]
    _ = s₀ * ((s₀ * s₁) * s₂) := by rw [hcomm]
    _ = (s₀ * s₀) * s₁ * s₂ := by simp only [mul_assoc]
    _ = s₁ * s₂ := by rw [h0, one_mul]
    _ = s₁ * (s₀ * s₀) * s₂ := by rw [h0, mul_one]
    _ = (s₁ * s₀) * (s₀ * s₂) := by simp only [mul_assoc]

lemma zpow_conj_inv {Γ : Type*} [Group Γ] {x y : Γ} (h : y * x = x⁻¹ * y) (n : ℤ) :
    y * x ^ n = x ^ (-n) * y := by
  have h1 : y * x * y⁻¹ = x⁻¹ := by rw [h, mul_assoc, mul_inv_cancel, mul_one]
  have hz : y * x ^ n * y⁻¹ = (y * x * y⁻¹) ^ n := conj_zpow.symm
  rw [h1, inv_zpow, ← zpow_neg] at hz
  have := congr_arg (· * y) hz
  simpa [mul_assoc] using this

lemma klein_zpow_b_a {Γ : Type*} [Group Γ] {a b : Γ} (hba : b * a = a⁻¹ * b) (j i : ℤ) :
    b ^ j * a ^ i = a ^ ((if j % 2 = 0 then (1 : ℤ) else -1) * i) * b ^ j := by
  have hba_inv : b * a⁻¹ = a * b := by
    have := zpow_conj_inv hba (-1)
    simpa using this
  have hb2 : b ^ (2 : ℤ) * a = a * b ^ (2 : ℤ) := by
    have : b ^ (2 : ℤ) = b * b := by simp [sq]
    rw [this, mul_assoc, hba, ← mul_assoc, hba_inv, mul_assoc]
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := Int.emod_two_eq_zero_or_one j
  have hcomm_even : ∀ k m : ℤ, b ^ (2 * k) * a ^ m = a ^ m * b ^ (2 * k) := by
    intro k m
    have hcomm2 : Commute (b ^ (2 : ℤ)) a := hb2
    rw [zpow_mul]
    exact (hcomm2.zpow_left k).zpow_right m
  rcases hmod with hm | hm
  · simp only [hm, ↓reduceIte, one_mul]
    have hj : j = 2 * (j / 2) := by omega
    rw [hj]; exact hcomm_even (j / 2) i
  · simp only [hm, one_ne_zero, ↓reduceIte, neg_mul, one_mul]
    have hj : j = 2 * (j / 2) + 1 := by omega
    rw [hj, zpow_add, zpow_one, mul_assoc, zpow_conj_inv hba i, ← mul_assoc, hcomm_even (j / 2) (-i),
        mul_assoc]

lemma evalK_mul {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) (u v : KleinElem) :
    evalK s₀ s₁ s₂ (mulK u v) = evalK s₀ s₁ s₂ u * evalK s₀ s₁ s₂ v := by
  set a := s₀ * s₁
  set b := s₀ * s₂
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have hs2i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2
  have hs0a : s₀ * a = a⁻¹ * s₀ := by
    simp only [a, mul_inv_rev, hs0i, hs1i, ← mul_assoc, h0, one_mul]
    rw [mul_assoc, h0, mul_one]
  have hs0b : s₀ * b = b⁻¹ * s₀ := by
    simp only [b, mul_inv_rev, hs0i, hs2i, ← mul_assoc, h0, one_mul]
    rw [mul_assoc, h0, mul_one]
  have hba : b * a = a⁻¹ * b := klein_conj_a h0 h1 hcomm
  rcases u with ⟨i1, j1, e1⟩
  rcases v with ⟨i2, j2, e2⟩
  cases e1 <;> cases e2 <;> simp only [evalK, mulK, Bool.false_eq_true, ↓reduceIte,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, mul_one]
  · calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * i2) * b ^ (j1 + j2)
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * i2) * b ^ j1) * b ^ j2 := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ i2) * b ^ j2 := by rw [← klein_zpow_b_a hba j1 i2]
      _ = a ^ i1 * b ^ j1 * (a ^ i2 * b ^ j2) := by simp only [mul_assoc]
  · calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * i2) * b ^ (j1 + j2) * s₀
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * i2) * b ^ j1) * b ^ j2 * s₀ := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ i2) * b ^ j2 * s₀ := by rw [← klein_zpow_b_a hba j1 i2]
      _ = a ^ i1 * b ^ j1 * (a ^ i2 * b ^ j2 * s₀) := by simp only [mul_assoc]
  · have hshift : s₀ * (a ^ i2 * b ^ j2) = a ^ (-i2) * b ^ (-j2) * s₀ := by
      rw [← mul_assoc, zpow_conj_inv hs0a i2, mul_assoc, zpow_conj_inv hs0b j2, ← mul_assoc]
    calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ (j1 + -j2) * s₀
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ j1) * b ^ (-j2) * s₀ := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ (-i2)) * b ^ (-j2) * s₀ := by rw [← klein_zpow_b_a hba j1 (-i2)]
      _ = a ^ i1 * b ^ j1 * (a ^ (-i2) * b ^ (-j2) * s₀) := by simp only [mul_assoc]
      _ = a ^ i1 * b ^ j1 * (s₀ * (a ^ i2 * b ^ j2)) := by rw [← hshift]
      _ = a ^ i1 * b ^ j1 * s₀ * (a ^ i2 * b ^ j2) := by simp only [mul_assoc]
  · have hshift : s₀ * (a ^ i2 * b ^ j2 * s₀) = a ^ (-i2) * b ^ (-j2) := by
      calc s₀ * (a ^ i2 * b ^ j2 * s₀)
          = (s₀ * a ^ i2) * b ^ j2 * s₀ := by simp only [mul_assoc]
        _ = (a ^ (-i2) * s₀) * b ^ j2 * s₀ := by rw [zpow_conj_inv hs0a i2]
        _ = a ^ (-i2) * (s₀ * b ^ j2) * s₀ := by simp only [mul_assoc]
        _ = a ^ (-i2) * (b ^ (-j2) * s₀) * s₀ := by rw [zpow_conj_inv hs0b j2]
        _ = a ^ (-i2) * b ^ (-j2) * (s₀ * s₀) := by simp only [mul_assoc]
        _ = a ^ (-i2) * b ^ (-j2) := by rw [h0, mul_one]
    calc a ^ (i1 + (if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ (j1 + -j2)
        = a ^ i1 * (a ^ ((if j1 % 2 = 0 then 1 else -1) * -i2) * b ^ j1) * b ^ (-j2) := by
          rw [zpow_add, zpow_add]; simp only [mul_assoc]
      _ = a ^ i1 * (b ^ j1 * a ^ (-i2)) * b ^ (-j2) := by rw [← klein_zpow_b_a hba j1 (-i2)]
      _ = a ^ i1 * b ^ j1 * (a ^ (-i2) * b ^ (-j2)) := by simp only [mul_assoc]
      _ = a ^ i1 * b ^ j1 * (s₀ * (a ^ i2 * b ^ j2 * s₀)) := by rw [← hshift]
      _ = a ^ i1 * b ^ j1 * s₀ * (a ^ i2 * b ^ j2 * s₀) := by simp only [mul_assoc]

lemma evalK_inv {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) (u : KleinElem) :
    evalK s₀ s₁ s₂ (invK u) = (evalK s₀ s₁ s₂ u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← evalK_mul h0 h1 h2 hcomm]
  rcases u with ⟨i, j, e⟩
  cases e <;> simp only [invK, mulK, evalK, Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
  · by_cases hj : j % 2 = 0
    · have hj' : (-j) % 2 = 0 := by omega
      simp [hj, hj']
    · have hj' : (-j) % 2 ≠ 0 := by omega
      simp [hj, hj']
  · by_cases hj : j % 2 = 0 <;> simp [hj]

lemma evalK_genK {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1) (c : Fin 3) :
    evalK s₀ s₁ s₂ (genK c) ∈ ({s₀, s₁, s₂} : Set Γ) := by
  have hs0i : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right h0
  have hs1i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1
  have hs2i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2
  fin_cases c
  · left; simp [evalK, genK]
  · right; left; simp [evalK, genK, mul_inv_rev, hs0i, hs1i, mul_assoc, h0]
  · right; right; simp [evalK, genK, mul_inv_rev, hs0i, hs2i, mul_assoc, h0]

def kleinPrefixes (w : List (Fin 3)) : List KleinElem :=
  w.scanl (fun acc c => mulK acc (genK c)) (0, 0, false)

lemma klein_cycle_of_word {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h1not : (1 : Γ) ∉ ({s₀, s₁, s₂} : Set Γ))
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂)
    (φ : Γ →* ℤˣ) (hφ0 : φ s₀ = -1) (hφ1 : φ s₁ = -1) (hφ2 : φ s₂ = -1)
    (w : List (Fin 3)) (hL : 3 ≤ w.length)
    (hend : evalK s₀ s₁ s₂ ((kleinPrefixes w).getLast (by simp [kleinPrefixes])) = 1)
    (forb : List KleinElem) (hforb : ∀ u ∈ forb, evalK s₀ s₁ s₂ u ≠ 1)
    (hdiff : ∀ i j : Fin w.length, i ≠ j →
      let pi := (kleinPrefixes w)[i.val]'(by simp [kleinPrefixes])
      let pj := (kleinPrefixes w)[j.val]'(by simp [kleinPrefixes])
      pi.2.2 = pj.2.2 → mulK (invK pi) pj ∈ forb) :
    HasSimpleCycleOfLen (cayleyGraph Γ {s₀, s₁, s₂} (three_inv_sym h0 h1 h2)) w.length := by
  have hφ_eval : ∀ u : KleinElem, φ (evalK s₀ s₁ s₂ u) = if u.2.2 then -1 else 1 := by
    intro ⟨i, j, e⟩
    have hφa : φ (s₀ * s₁) = 1 := by rw [map_mul, hφ0, hφ1]; rfl
    have hφb : φ (s₀ * s₂) = 1 := by rw [map_mul, hφ0, hφ2]; rfl
    cases e <;> simp [evalK, map_mul, map_zpow, hφa, hφb, hφ0]
  let f : Fin w.length → Γ := fun i =>
    evalK s₀ s₁ s₂ ((kleinPrefixes w)[i.val]'(by simp [kleinPrefixes]))
  apply cayley_cycle_of_seq h1not hL f
  · intro i j hij
    by_contra hne
    let pi := (kleinPrefixes w)[i.val]'(by simp [kleinPrefixes])
    let pj := (kleinPrefixes w)[j.val]'(by simp [kleinPrefixes])
    have hpar : pi.2.2 = pj.2.2 := by
      have hφ := congr_arg φ hij
      simp only [f] at hφ
      rw [hφ_eval pi, hφ_eval pj] at hφ
      cases h1' : pi.2.2 <;> cases h2' : pj.2.2 <;> simp [h1', h2'] at hφ ⊢
    have heval1 : evalK s₀ s₁ s₂ (mulK (invK pi) pj) = 1 := by
      rw [evalK_mul h0 h1 h2 hcomm, evalK_inv h0 h1 h2 hcomm]
      exact inv_mul_eq_one.mpr hij
    exact hforb _ (hdiff i j hne hpar) heval1
  · intro i
    have hscan : ∀ k (hk : k < w.length),
        (kleinPrefixes w)[k + 1]'(by simp [kleinPrefixes]; omega) =
        mulK ((kleinPrefixes w)[k]'(by simp [kleinPrefixes]; omega)) (genK (w[k]'hk)) := by
      intro k hk
      simp only [kleinPrefixes, List.getElem_scanl]
      rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
      rfl
    by_cases hi : i.val + 1 < w.length
    · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hi
      simp only [f, hmod]
      rw [hscan i.val i.isLt, evalK_mul h0 h1 h2 hcomm, inv_mul_cancel_left]
      exact evalK_genK h0 h1 h2 (w[i.val]'i.isLt)
    · have hi_eq : i.val + 1 = w.length := by omega
      have hmod : (i.val + 1) % w.length = 0 := by rw [hi_eq, Nat.mod_self]
      simp only [f, hmod]
      have h0elem : (kleinPrefixes w)[0]'(by simp [kleinPrefixes]) = (0, 0, false) := by
        simp [kleinPrefixes]
      have hlast : (kleinPrefixes w)[w.length]'(by simp [kleinPrefixes]) =
                   (kleinPrefixes w).getLast (by simp [kleinPrefixes]) := by
        simp only [kleinPrefixes, List.getLast_eq_getElem, List.length_scanl, Nat.add_sub_cancel]
      have hstep_last : evalK s₀ s₁ s₂ ((kleinPrefixes w)[i.val]'(by simp [kleinPrefixes])) *
                        evalK s₀ s₁ s₂ (genK (w[i.val]'i.isLt)) = 1 := by
        rw [← evalK_mul h0 h1 h2 hcomm, ← hscan i.val i.isLt]
        simpa [hi_eq, hlast] using hend
      rw [h0elem]
      have heval0 : evalK s₀ s₁ s₂ (0, 0, false) = 1 := by simp [evalK]
      rw [heval0, mul_one, inv_eq_of_mul_eq_one_right hstep_last]
      exact evalK_genK h0 h1 h2 (w[i.val]'i.isLt)

def symKlein (L : List KleinElem) : List KleinElem := L ++ L.map invK

lemma evalK_ne_one_symKlein {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂) {L : List KleinElem}
    (h : ∀ u ∈ L, evalK s₀ s₁ s₂ u ≠ 1) : ∀ u ∈ symKlein L, evalK s₀ s₁ s₂ u ≠ 1 := by
  intro u hu
  simp only [symKlein, List.mem_append, List.mem_map] at hu
  rcases hu with h1' | ⟨v, hv, rfl⟩
  · exact h u h1'
  · rw [evalK_inv h0 h1 h2 hcomm]; exact inv_ne_one.mpr (h v hv)

/-- **Theorem 4 (Klein-Bottle-by-ℤ₂ Bipartite Theorem)**. -/
theorem klein_by_z2_bipartite_c4_c8_c16
    {Γ : Type*} [Group Γ] {s₀ s₁ s₂ : Γ}
    (h0 : s₀ * s₀ = 1) (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1)
    (h0ne1 : s₀ ≠ 1) (h1ne1 : s₁ ≠ 1) (h2ne1 : s₂ ≠ 1)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂)
    (hcomm : s₂ * (s₀ * s₁) = (s₀ * s₁) * s₂)
    (φ : Γ →* ℤˣ) (hφ0 : φ s₀ = -1) (hφ1 : φ s₁ = -1) (hφ2 : φ s₂ = -1) :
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
  let trivK : List KleinElem := [(1, 0, false), (0, 1, false), (-1, 1, false)]
  have htrivK : ∀ u ∈ trivK, evalK s₀ s₁ s₂ u ≠ 1 := by
    intro u hu
    simp only [trivK, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · simp only [evalK, zpow_one, zpow_zero, Bool.false_eq_true, ↓reduceIte, mul_one]
      intro h; exact h01 (by rw [← hs1i]; exact eq_inv_of_mul_eq_one_left h)
    · simp only [evalK, zpow_zero, zpow_one, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
      intro h; exact h02 (by rw [← hs2i]; exact eq_inv_of_mul_eq_one_left h)
    · simp only [evalK, zpow_neg_one, zpow_one, Bool.false_eq_true, ↓reduceIte, mul_one,
        mul_inv_rev, hs0i, hs1i, mul_assoc]
      intro h
      have h' : s₁ * (s₀ * (s₀ * s₂)) = 1 := by simpa [mul_assoc] using h
      rw [← mul_assoc s₀, h0, one_mul] at h'
      exact h12 (by rw [← hs2i]; exact eq_inv_of_mul_eq_one_left h')
  by_cases hk1 : evalK s₀ s₁ s₂ (-2, 1, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [1, 0, 1, 2] (by decide) hk1 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk2 : evalK s₀ s₁ s₂ (2, 0, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 0, 1] (by decide) hk2 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk3 : evalK s₀ s₁ s₂ (1, 2, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 2, 1, 2] (by decide) hk3 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk4 : evalK s₀ s₁ s₂ (-1, 2, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [1, 2, 0, 2] (by decide) hk4 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk5 : evalK s₀ s₁ s₂ (0, 2, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 2, 0, 2] (by decide) hk5 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  by_cases hk6 : evalK s₀ s₁ s₂ (1, 1, false) = 1
  · left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 0, 2] (by decide) hk6 (symKlein trivK) (evalK_ne_one_symKlein h0 h1 h2 hcomm htrivK) (by decide)
  let c4K : List KleinElem :=
    [(-2, 1, false), (2, 0, false), (1, 2, false), (-1, 2, false), (0, 2, false), (1, 1, false)] ++ trivK
  have hc4K : ∀ u ∈ c4K, evalK s₀ s₁ s₂ u ≠ 1 := by
    intro u hu
    simp only [c4K, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with (rfl | rfl | rfl | rfl | rfl | rfl) | ht
    · exact hk1
    · exact hk2
    · exact hk3
    · exact hk4
    · exact hk5
    · exact hk6
    · exact htrivK u ht
  by_cases hk7 : evalK s₀ s₁ s₂ (-3, 1, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [1, 0, 2, 1, 0, 2, 1, 2] (by decide) hk7 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  by_cases hk8 : evalK s₀ s₁ s₂ (3, 0, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 2, 0, 1, 2, 0, 1] (by decide) hk8 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  by_cases hk9 : evalK s₀ s₁ s₂ (2, 2, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 0, 2, 0, 2, 0, 1] (by decide) hk9 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  by_cases hk10 : evalK s₀ s₁ s₂ (2, 1, false) = 1
  · right; left; exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
      [0, 1, 2, 0, 1, 2, 0, 2] (by decide) hk10 (symKlein c4K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc4K) (by decide)
  let c8K : List KleinElem := [(-3, 1, false), (3, 0, false), (2, 2, false), (2, 1, false)] ++ c4K
  have hc8K : ∀ u ∈ c8K, evalK s₀ s₁ s₂ u ≠ 1 := by
    intro u hu
    simp only [c8K, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with (rfl | rfl | rfl | rfl) | h4
    · exact hk7
    · exact hk8
    · exact hk9
    · exact hk10
    · exact hc4K u h4
  right; right
  exact klein_cycle_of_word h0 h1 h2 h1not hcomm φ hφ0 hφ1 hφ2
    [0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 0, 2] (by decide)
    (by simp [kleinPrefixes, mulK, genK, evalK])
    (symKlein c8K) (evalK_ne_one_symKlein h0 h1 h2 hcomm hc8K) (by decide)

end E64Wave9Agent2
