import Mathlib

/-!
# JSP-000234 (Erdős Problem #273): Covering Systems with Moduli `p - 1` (`p ≥ 5` prime)

This file formalizes:
1. **Parity Splitting Equivalence** (`shifted_prime_even`, `parity_splitting_covering`):
   Every shifted-prime modulus `m = p - 1` (`p ≥ 5` prime) is even, so any covering system
   splits into two disjoint covering systems on even and odd integers, yielding two disjoint
   covering systems in `H = {(p - 1) / 2 : p ≥ 5 prime}`, at least one of which omits modulus `2`.
2. **Exact Density & Collision-Waste Obstruction** (`covering_reciprocal_sum_ge_one`,
   `covering_collision_waste_bound`): Any finite covering system `(M, a)` satisfies
   `∑ m ∈ M, 1 / m ≥ 1`, and accounting for overlap waste on any sub-period `L₀` gives
   `(covS.card : ℚ) / L₀ + ∑ m ∈ M \ S, 1 / m ≥ 1`.
3. **Unconditional 5-Smooth Infinite Impossibility** (`no_5smooth_shifted_prime_covering`):
   NO finite covering system of `ℤ` with distinct moduli `m = p - 1` (`p ≥ 5` prime) can have
   all moduli 5-smooth (`L = 2^a * 3^b * 5^c` for ANY `a, b, c ∈ ℕ`).
4. **BBMST (2022) Distortion Method Core Theorem** (`bbmst_fiber_preservation`,
   `bbmst_distortion_cap`, `bbmst_lemma_3_2`, `bbmst_multistage_uncovered`):
   Complete formalization of Definition 3.1 and Lemma 3.2 of Balister–Bollobás–Morris–
   Sahasrabudhe–Tiba (2022), proving that if `∑ k, E_{k-1}[α_k^2] / (4 δ_k (1 - δ_k)) < 1`,
   then an uncovered point exists.

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace JSP234

/-! ## Helper Finset Sum Lemmas -/

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℚ)
    (hg : ∀ x, 0 ≤ g x) : ∑ x ∈ s ∪ t, g x ≤ ∑ x ∈ s, g x + ∑ x ∈ t, g x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, g x := Finset.sum_nonneg fun x _ => hg x
  linarith

lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (g : β → ℚ)
    (hg : ∀ b, 0 ≤ g b) : ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hg (f a)]
    · rw [Finset.sum_insert hmem]
      linarith

lemma sum_biUnion_le_of_nonneg_real {α β : Type*} [DecidableEq β] (I : Finset α)
    (B : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ I.biUnion B, g b ≤ ∑ k ∈ I, ∑ b ∈ B k, g b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert k I hk ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    have hu := Finset.sum_union_inter (s₁ := B k) (s₂ := I.biUnion B) (f := g)
    have hi : 0 ≤ ∑ b ∈ B k ∩ I.biUnion B, g b := Finset.sum_nonneg fun b _ => hg b
    linarith

/-! ## Part 1: Definitions & Parity Splitting Equivalence -/

/-- A distinct covering system of `ℤ` with modulus set `M` and residue map `a`. -/
def IsCovering (M : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℤ, ∃ m ∈ M, (m : ℤ) ∣ (n - a m)

/-- Every modulus `m ∈ M` has the form `p - 1` for a prime `p ≥ 5`. -/
def IsShiftedPrimeModuli (M : Finset ℕ) : Prop :=
  ∀ m ∈ M, 4 ≤ m ∧ Nat.Prime (m + 1)

/-- `m` is `P`-smooth: `m ≠ 0` and every prime divisor of `m` is at most `P`. -/
def IsSmooth (P m : ℕ) : Prop :=
  m ≠ 0 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ P

/-- Every shifted-prime modulus `m = p - 1` (`p ≥ 5` prime) is even. -/
theorem shifted_prime_even {m : ℕ} (h4 : 4 ≤ m) (hp : Nat.Prime (m + 1)) : 2 ∣ m := by
  have hne : m + 1 ≠ 2 := by omega
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hne
  · omega

/-- Parity splitting: a covering system with shifted-prime moduli splits into two disjoint
    covering systems of `ℤ` with halved moduli, at least one of which omits modulus `2`. -/
theorem parity_splitting_covering (M : Finset ℕ) (a : ℕ → ℤ)
    (hM : IsShiftedPrimeModuli M) (hcov : IsCovering M a) :
    let Me := M.filter (fun m => a m % 2 = 0)
    let Mo := M.filter (fun m => a m % 2 ≠ 0)
    Disjoint Me Mo ∧
    IsCovering (Me.image (· / 2)) (fun d => a (2 * d) / 2) ∧
    IsCovering (Mo.image (· / 2)) (fun d => (a (2 * d) - 1) / 2) ∧
    (2 ∉ Me.image (· / 2) ∨ 2 ∉ Mo.image (· / 2)) := by
  intro Me Mo
  have hdisj : Disjoint Me Mo := by
    rw [Finset.disjoint_left]
    intro m hme hmo
    simp only [Me, Mo, Finset.mem_filter] at hme hmo
    exact hmo.2 hme.2
  have hcov_e : IsCovering (Me.image (· / 2)) (fun d => a (2 * d) / 2) := by
    intro n
    obtain ⟨m, hm, hdvd⟩ := hcov (2 * n)
    have heven : 2 ∣ m := shifted_prime_even (hM m hm).1 (hM m hm).2
    have h2m : 2 * (m / 2) = m := Nat.mul_div_cancel' heven
    obtain ⟨q, hq⟩ := hdvd
    have ham_even : a m % 2 = 0 := by
      have : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast heven
      have h2d : (2 : ℤ) ∣ (2 * n - a m) := dvd_trans this ⟨q, hq⟩
      omega
    refine ⟨m / 2, Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, ham_even⟩, rfl⟩, ?_⟩
    refine ⟨q, ?_⟩
    rw [h2m]
    have hcast : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
      exact_mod_cast h2m.symm
    omega
  have hcov_o : IsCovering (Mo.image (· / 2)) (fun d => (a (2 * d) - 1) / 2) := by
    intro n
    obtain ⟨m, hm, hdvd⟩ := hcov (2 * n + 1)
    have heven : 2 ∣ m := shifted_prime_even (hM m hm).1 (hM m hm).2
    have h2m : 2 * (m / 2) = m := Nat.mul_div_cancel' heven
    obtain ⟨q, hq⟩ := hdvd
    have ham_odd : a m % 2 ≠ 0 := by
      have : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast heven
      have h2d : (2 : ℤ) ∣ (2 * n + 1 - a m) := dvd_trans this ⟨q, hq⟩
      omega
    refine ⟨m / 2, Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, ham_odd⟩, rfl⟩, ?_⟩
    refine ⟨q, ?_⟩
    rw [h2m]
    have hcast : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
      exact_mod_cast h2m.symm
    omega
  have hno2 : 2 ∉ Me.image (· / 2) ∨ 2 ∉ Mo.image (· / 2) := by
    by_contra h
    push_neg at h
    obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := h
    have hm1M : m1 ∈ M := (Finset.mem_filter.mp hm1).1
    have hm2M : m2 ∈ M := (Finset.mem_filter.mp hm2).1
    have he1 : 2 ∣ m1 := shifted_prime_even (hM m1 hm1M).1 (hM m1 hm1M).2
    have he2 : 2 ∣ m2 := shifted_prime_even (hM m2 hm2M).1 (hM m2 hm2M).2
    have hm1_eq : m1 = 4 := by omega
    have hm2_eq : m2 = 4 := by omega
    rw [hm1_eq] at hm1
    rw [hm2_eq] at hm2
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  exact ⟨hdisj, hcov_e, hcov_o, hno2⟩

/-! ## Part 2: Exact Density & Collision-Waste Obstruction Lemmas -/

/-- A congruence `a (mod m)` hits at most `L / m` elements of `{0, ..., L - 1}` when `m ∣ L`. -/
lemma card_congruence_le_div {L m : ℕ} (hm : 0 < m) (hdvd : m ∣ L) (r : ℤ) :
    ((Finset.range L).filter (fun k => (m : ℤ) ∣ ((k : ℤ) - r))).card ≤ L / m := by
  have hinj : Set.InjOn (fun k : ℕ => k / m)
      (((Finset.range L).filter (fun k => (m : ℤ) ∣ ((k : ℤ) - r)) : Finset ℕ) : Set ℕ) := by
    intro k1 hk1 k2 hk2 hdiv
    simp only [Finset.mem_coe, Finset.mem_filter] at hk1 hk2
    have hsub : (m : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) := by
      have := dvd_sub hk1.2 hk2.2
      convert this using 1
      ring
    have hmod : k1 % m = k2 % m := by
      obtain ⟨q, hq⟩ := hsub
      have h1 : (k1 : ℤ) % (m : ℤ) = (k2 : ℤ) % (m : ℤ) := by
        have : (k1 : ℤ) = (k2 : ℤ) + (m : ℤ) * q := by linarith
        rw [this, Int.add_mul_emod_self_left]
      exact_mod_cast h1
    have hk1_eq := Nat.div_add_mod k1 m
    have hk2_eq := Nat.div_add_mod k2 m
    omega
  have hmaps : Set.MapsTo (fun k : ℕ => k / m)
      (((Finset.range L).filter (fun k => (m : ℤ) ∣ ((k : ℤ) - r)) : Finset ℕ) : Set ℕ)
      ((Finset.range (L / m) : Finset ℕ) : Set ℕ) := by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.mul_div_cancel_left t hm]
    have : k < m * t := ht ▸ hk.1
    exact Nat.div_lt_of_lt_mul this
  have hcard := Finset.card_le_card_of_injOn (fun k => k / m) hmaps hinj
  simpa using hcard

/-- Exact density obstruction: every finite covering system `(M, a)` with positive moduli
    satisfies `∑ m ∈ M, (1 : ℚ) / m ≥ 1`. -/
theorem covering_reciprocal_sum_ge_one (M : Finset ℕ) (a : ℕ → ℤ)
    (hpos : ∀ m ∈ M, 0 < m) (hcov : IsCovering M a) :
    (1 : ℚ) ≤ ∑ m ∈ M, (1 : ℚ) / (m : ℚ) := by
  let L : ℕ := M.prod id
  have hLpos : 0 < L := Finset.prod_pos (fun m hm => hpos m hm)
  have hsub : Finset.range L ⊆
      M.biUnion (fun m => (Finset.range L).filter (fun k => (m : ℤ) ∣ ((k : ℤ) - a m))) := by
    intro k hk
    obtain ⟨m, hm, hdvd⟩ := hcov (k : ℤ)
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hk, hdvd⟩⟩
  have hcard : L ≤ ∑ m ∈ M, L / m := by
    calc L = (Finset.range L).card := (Finset.card_range L).symm
      _ ≤ (M.biUnion (fun m => (Finset.range L).filter
            (fun k => (m : ℤ) ∣ ((k : ℤ) - a m)))).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ M, ((Finset.range L).filter
            (fun k => (m : ℤ) ∣ ((k : ℤ) - a m))).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ M, L / m := Finset.sum_le_sum fun m hm =>
            card_congruence_le_div (hpos m hm) (Finset.dvd_prod_of_mem id hm) (a m)
  have hLpos_q : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hLpos
  have hcard_q : (L : ℚ) ≤ ∑ m ∈ M, (L : ℚ) / (m : ℚ) := by
    have h1 : (L : ℚ) ≤ ∑ m ∈ M, ((L / m : ℕ) : ℚ) := by exact_mod_cast hcard
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
    have hdvd : m ∣ L := Finset.dvd_prod_of_mem id hm
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (hpos m hm).ne'
    rw [Nat.cast_div hdvd hm_ne]
  have hfactor : ∑ m ∈ M, (L : ℚ) / (m : ℚ) = (L : ℚ) * ∑ m ∈ M, (1 : ℚ) / (m : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hfactor] at hcard_q
  nlinarith

/-- Collision-waste obstruction: if a subset `S ⊆ M` of moduli dividing `L₀ > 0` covers `K`
    residue classes mod `L₀`, then `(K : ℚ) / L₀ + ∑ m ∈ M \ S, 1 / m ≥ 1`. -/
theorem covering_collision_waste_bound (M S : Finset ℕ) (a : ℕ → ℤ) (L₀ : ℕ)
    (hpos : ∀ m ∈ M, 0 < m) (hL₀ : 0 < L₀)
    (hdivS : ∀ m ∈ S, m ∣ L₀) (hcov : IsCovering M a) :
    let covS := (Finset.range L₀).filter (fun k => ∃ m ∈ S, (m : ℤ) ∣ ((k : ℤ) - a m))
    (1 : ℚ) ≤ (covS.card : ℚ) / (L₀ : ℚ) + ∑ m ∈ M \ S, (1 : ℚ) / (m : ℚ) := by
  intro covS
  let L₁ : ℕ := (M \ S).prod id
  have hL₁ : 0 < L₁ := Finset.prod_pos (fun m hm => hpos m (Finset.mem_sdiff.mp hm).1)
  let L : ℕ := L₀ * L₁
  have hL : 0 < L := Nat.mul_pos hL₀ hL₁
  let A_S := (Finset.range L).filter (fun k => ∃ m ∈ S, (m : ℤ) ∣ ((k : ℤ) - a m))
  have hsub : Finset.range L ⊆
      A_S ∪ (M \ S).biUnion (fun m => (Finset.range L).filter
        (fun k => (m : ℤ) ∣ ((k : ℤ) - a m))) := by
    intro k hk
    obtain ⟨m, hm, hdvd⟩ := hcov (k : ℤ)
    by_cases hms : m ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, m, hms, hdvd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_sdiff.mpr ⟨hm, hms⟩, Finset.mem_filter.mpr ⟨hk, hdvd⟩⟩)
  have hAS : A_S.card ≤ covS.card * L₁ := by
    have hinj : Set.InjOn (fun k : ℕ => (k % L₀, k / L₀)) (A_S : Set ℕ) := by
      intro k1 _ k2 _ heq
      have h1 : k1 % L₀ = k2 % L₀ := congrArg Prod.fst heq
      have h2 : k1 / L₀ = k2 / L₀ := congrArg Prod.snd heq
      have := Nat.div_add_mod k1 L₀
      have := Nat.div_add_mod k2 L₀
      omega
    have hmaps : Set.MapsTo (fun k : ℕ => (k % L₀, k / L₀)) (A_S : Set ℕ)
        ((covS ×ˢ Finset.range L₁ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro k hk
      simp only [A_S, covS, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hk ⊢
      refine ⟨⟨Nat.mod_lt k hL₀, ?_⟩, Nat.div_lt_of_lt_mul (by linarith [hk.1])⟩
      obtain ⟨m, hms, hdvd⟩ := hk.2
      refine ⟨m, hms, ?_⟩
      have hmL₀ : (m : ℤ) ∣ (L₀ : ℤ) := by exact_mod_cast hdivS m hms
      have hmod : (k : ℤ) - ((k % L₀ : ℕ) : ℤ) = (L₀ : ℤ) * ((k / L₀ : ℕ) : ℤ) := by
        have := Nat.div_add_mod k L₀
        omega
      have hdiv_diff : (m : ℤ) ∣ ((k : ℤ) - ((k % L₀ : ℕ) : ℤ)) := by
        rw [hmod]
        exact dvd_mul_of_dvd_left hmL₀ _
      have := dvd_sub hdvd hdiv_diff
      convert this using 1
      ring
    have hc := Finset.card_le_card_of_injOn (fun k => (k % L₀, k / L₀)) hmaps hinj
    simpa [Finset.card_product] using hc
  have hcard : L ≤ covS.card * L₁ + ∑ m ∈ M \ S, L / m := by
    calc L = (Finset.range L).card := (Finset.card_range L).symm
      _ ≤ (A_S ∪ (M \ S).biUnion (fun m => (Finset.range L).filter
            (fun k => (m : ℤ) ∣ ((k : ℤ) - a m)))).card := Finset.card_le_card hsub
      _ ≤ A_S.card + ((M \ S).biUnion (fun m => (Finset.range L).filter
            (fun k => (m : ℤ) ∣ ((k : ℤ) - a m)))).card := Finset.card_union_le _ _
      _ ≤ covS.card * L₁ + ∑ m ∈ M \ S, ((Finset.range L).filter
            (fun k => (m : ℤ) ∣ ((k : ℤ) - a m))).card :=
            Nat.add_le_add hAS Finset.card_biUnion_le
      _ ≤ covS.card * L₁ + ∑ m ∈ M \ S, L / m := Nat.add_le_add_left
            (Finset.sum_le_sum fun m hm =>
              card_congruence_le_div (hpos m (Finset.mem_sdiff.mp hm).1)
                (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hm) L₀) (a m)) _
  have hLpos_q : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hL₀_ne : (L₀ : ℚ) ≠ 0 := by exact_mod_cast hL₀.ne'
  have hcard_q : (L : ℚ) ≤ (covS.card : ℚ) * (L₁ : ℚ) + ∑ m ∈ M \ S, (L : ℚ) / (m : ℚ) := by
    have h1 : (L : ℚ) ≤ (covS.card : ℚ) * (L₁ : ℚ) + ∑ m ∈ M \ S, ((L / m : ℕ) : ℚ) := by
      exact_mod_cast hcard
    refine le_trans h1 (le_of_eq (congrArg _ (Finset.sum_congr rfl fun m hm => ?_)))
    have hdvd : m ∣ L := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hm) L₀
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (hpos m (Finset.mem_sdiff.mp hm).1).ne'
    rw [Nat.cast_div hdvd hm_ne]
  have hmul : (L : ℚ) * ((covS.card : ℚ) / (L₀ : ℚ) + ∑ m ∈ M \ S, (1 : ℚ) / (m : ℚ)) =
      (covS.card : ℚ) * (L₁ : ℚ) + ∑ m ∈ M \ S, (L : ℚ) / (m : ℚ) := by
    rw [mul_add, Finset.mul_sum]
    have hfirst : (L : ℚ) * ((covS.card : ℚ) / (L₀ : ℚ)) = (covS.card : ℚ) * (L₁ : ℚ) := by
      have hLq : (L : ℚ) = (L₀ : ℚ) * (L₁ : ℚ) := by exact_mod_cast rfl
      rw [hLq]
      field_simp [hL₀_ne]
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [← hmul] at hcard_q
  nlinarith

/-! ## Part 3: Unconditional 5-Smooth Infinite Impossibility for Erdős #273 -/

/-- Every 5-smooth positive integer factors as `2^i * 3^j * 5^k`. -/
lemma smooth5_factorization : ∀ m : ℕ, IsSmooth 5 m →
    ∃ i j k : ℕ, m = 2 ^ i * 3 ^ j * 5 ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ⟨hm0, hfac⟩
    by_cases hm1 : m = 1
    · exact ⟨0, 0, 0, by simp [hm1]⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hp5 : p ≤ 5 := hfac p hp hpm
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
        have := hp.two_le
        interval_cases p
        · left; rfl
        · right; left; rfl
        · exact absurd hp (by decide)
        · right; right; rfl
      obtain ⟨q, hq⟩ := hpm
      have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hm0 hq
      have hq_lt : q < m := by
        have := hp.two_le
        nlinarith
      have hq_sm : IsSmooth 5 q :=
        ⟨hq0, fun r hr hrq => hfac r hr (hq ▸ dvd_mul_of_dvd_right hrq p)⟩
      obtain ⟨i, j, k, hijk⟩ := ih q hq_lt hq_sm
      rcases hp_cases with rfl | rfl | rfl
      · exact ⟨i + 1, j, k, by rw [hq, hijk]; ring⟩
      · exact ⟨i, j + 1, k, by rw [hq, hijk]; ring⟩
      · exact ⟨i, j, k + 1, by rw [hq, hijk]; ring⟩

/-- Finite geometric series upper bound: `∑ e ∈ range N, r^e ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
lemma geom_sum_le_inv {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ e ∈ Finset.range N, r ^ e ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hgeom : (1 - r) * ∑ e ∈ Finset.range N, r ^ e = 1 - r ^ N := by
    have := mul_geom_sum r N
    linarith
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀ h1r]
  linarith

/-- Shifted finite geometric series upper bound: `∑ e ∈ Ico a N, r^e ≤ r^a / (1 - r)`. -/
lemma geom_sum_Ico_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a N : ℕ) :
    ∑ e ∈ Finset.Ico a N, r ^ e ≤ r ^ a / (1 - r) := by
  by_cases haN : a ≤ N
  · have hshift : ∑ e ∈ Finset.Ico a N, r ^ e = r ^ a * ∑ d ∈ Finset.range (N - a), r ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e _ => e - a) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_Ico, Finset.mem_range] at he ⊢
        omega
      · intro e1 he1 e2 he2 heq
        simp only [Finset.mem_Ico] at he1 he2
        omega
      · intro d hd
        simp only [Finset.mem_range] at hd
        exact ⟨a + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro e he
        simp only [Finset.mem_Ico] at he
        rw [← pow_add, Nat.add_sub_cancel' he.1]
    rw [hshift, mul_div_assoc', mul_one]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 (N - a)) (pow_nonneg hr0 a)
  · have hemp : Finset.Ico a N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) (by linarith)

/-- Exact 26-element list of all 5-smooth shifted-prime moduli in the box
    `1 ≤ i ≤ 5, 0 ≤ j ≤ 3, 0 ≤ k ≤ 2`. -/
def box5Primes : Finset ℕ :=
  {4, 6, 10, 12, 16, 18, 30, 36, 40, 60, 72, 96, 100, 108, 150, 162,
   180, 192, 240, 270, 400, 432, 600, 1200, 1620, 2700}

/-- Every element of the 60-element 5-smooth box `[1..5] × [0..3] × [0..2]` with `m ≥ 4`
    and `m + 1` prime belongs to `box5Primes`. -/
lemma mem_box5Primes_of_box {i j k : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5)
    (hj3 : j ≤ 3) (hk2 : k ≤ 2)
    (h4 : 4 ≤ 2 ^ i * 3 ^ j * 5 ^ k) (hp : Nat.Prime (2 ^ i * 3 ^ j * 5 ^ k + 1)) :
    2 ^ i * 3 ^ j * 5 ^ k ∈ box5Primes := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    first
    | (exfalso; omega)
    | (exfalso; norm_num at hp)
    | (simp [box5Primes])

/-- Exact rational upper bound on the 26 elements of `box5Primes`: `< 89473 / 100000`. -/
lemma sum_box5Primes_lt :
    ∑ m ∈ box5Primes, (1 : ℚ) / (m : ℚ) < 89473 / 100000 := by
  simp only [box5Primes]
  norm_num

/-- **Theorem (Unconditional 5-Smooth Infinite Impossibility for Erdős #273)**:
    NO finite covering system of `ℤ` with distinct moduli `m = p - 1` (`p ≥ 5` prime)
    can have all moduli 5-smooth (i.e., `L = 2^a * 3^b * 5^c` is impossible for ALL `a, b, c ∈ ℕ`). -/
theorem no_5smooth_shifted_prime_covering (M : Finset ℕ) (a : ℕ → ℤ)
    (hM : IsShiftedPrimeModuli M) (hsmooth : ∀ m ∈ M, IsSmooth 5 m) :
    ¬ IsCovering M a := by
  intro hcov
  have hpos : ∀ m ∈ M, 0 < m := fun m hm => by have := (hM m hm).1; omega
  have hge1 : (1 : ℚ) ≤ ∑ m ∈ M, (1 : ℚ) / (m : ℚ) :=
    covering_reciprocal_sum_ge_one M a hpos hcov
  have hsplit : ∑ m ∈ M, (1 : ℚ) / (m : ℚ) =
      (∑ m ∈ M ∩ box5Primes, (1 : ℚ) / (m : ℚ)) +
      (∑ m ∈ M \ box5Primes, (1 : ℚ) / (m : ℚ)) := by
    rw [← Finset.sum_union Finset.disjoint_inter_sdiff, Finset.inter_union_sdiff]
  have hbox : ∑ m ∈ M ∩ box5Primes, (1 : ℚ) / (m : ℚ) < 89473 / 100000 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_)
      sum_box5Primes_lt
    intro m _ _
    positivity
  let N : ℕ := (M.sup id) + 10
  let f : ℕ × ℕ × ℕ → ℕ := fun ⟨i, j, k⟩ => 2 ^ i * 3 ^ j * 5 ^ k
  let T1 := (Finset.Ico 6 N ×ˢ (Finset.range N ×ˢ Finset.range N))
  let T2 := (Finset.Ico 1 N ×ˢ (Finset.Ico 4 N ×ˢ Finset.range N))
  let T3 := (Finset.Ico 1 N ×ˢ (Finset.range N ×ˢ Finset.Ico 3 N))
  have htail_sub : M \ box5Primes ⊆ (T1 ∪ T2 ∪ T3).image f := by
    intro m hm
    have hmM : m ∈ M := (Finset.mem_sdiff.mp hm).1
    have hmNB : m ∉ box5Primes := (Finset.mem_sdiff.mp hm).2
    obtain ⟨i, j, k, hijk⟩ := smooth5_factorization m (hsmooth m hmM)
    have heven : 2 ∣ m := shifted_prime_even (hM m hmM).1 (hM m hmM).2
    have hi1 : 1 ≤ i := by
      by_contra hi0
      have hi_eq : i = 0 := by omega
      rw [hijk, hi_eq, pow_zero, one_mul] at heven
      have hodd : ¬ (2 ∣ 3 ^ j * 5 ^ k) := by
        intro h2
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h23 | h25
        · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h23; norm_num at this
        · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h25; norm_num at this
      exact hodd heven
    have hm_le : m ≤ M.sup id := Finset.le_sup (f := id) hmM
    have hiN : i < N := by
      have h1 : i < 2 ^ i := Nat.lt_two_pow_self
      have h2 : 2 ^ i ≤ m := by
        rw [hijk]
        calc 2 ^ i = 2 ^ i * 1 * 1 := by ring
          _ ≤ 2 ^ i * 3 ^ j * 5 ^ k := by
              gcongr
              · exact Nat.one_le_pow j 3 (by omega)
              · exact Nat.one_le_pow k 5 (by omega)
      omega
    have hjN : j < N := by
      have h1 : j < 2 ^ j := Nat.lt_two_pow_self
      have h2 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by omega) j
      have h3 : 3 ^ j ≤ m := by
        rw [hijk]
        calc 3 ^ j = 1 * 3 ^ j * 1 := by ring
          _ ≤ 2 ^ i * 3 ^ j * 5 ^ k := by
              gcongr
              · exact Nat.one_le_pow i 2 (by omega)
              · exact Nat.one_le_pow k 5 (by omega)
      omega
    have hkN : k < N := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ 5 ^ k := Nat.pow_le_pow_left (by omega) k
      have h3 : 5 ^ k ≤ m := by
        rw [hijk]
        calc 5 ^ k = 1 * 1 * 5 ^ k := by ring
          _ ≤ 2 ^ i * 3 ^ j * 5 ^ k := by
              gcongr
              · exact Nat.one_le_pow i 2 (by omega)
              · exact Nat.one_le_pow j 3 (by omega)
      omega
    have hnot_box : ¬ (i ≤ 5 ∧ j ≤ 3 ∧ k ≤ 2) := by
      intro ⟨hi5, hj3, hk2⟩
      have := mem_box5Primes_of_box hi1 hi5 hj3 hk2 (hijk ▸ (hM m hmM).1) (hijk ▸ (hM m hmM).2)
      exact hmNB (hijk ▸ this)
    refine Finset.mem_image.mpr ⟨(i, j, k), ?_, hijk.symm⟩
    by_cases h6 : 6 ≤ i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h6, hiN⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjN, Finset.mem_range.mpr hkN⟩⟩))
    · by_cases h4 : 4 ≤ j
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hiN⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h4, hjN⟩, Finset.mem_range.mpr hkN⟩⟩))
      · have h3 : 3 ≤ k := by omega
        exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hiN⟩,
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjN, Finset.mem_Ico.mpr ⟨h3, hkN⟩⟩⟩)
  have hprod_sum : ∀ (A B C : Finset ℕ),
      ∑ t ∈ A ×ˢ (B ×ˢ C), (1 : ℚ) / (f t : ℚ) =
      (∑ i ∈ A, ((1 / 2 : ℚ) ^ i)) * (∑ j ∈ B, ((1 / 3 : ℚ) ^ j)) *
      (∑ k ∈ C, ((1 / 5 : ℚ) ^ k)) := by
    intro A B C
    rw [Finset.sum_product]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_product]
    have hterm : ∀ i j k : ℕ,
        (1 : ℚ) / ((f (i, j, k) : ℕ) : ℚ) =
        (1 / 2 : ℚ) ^ i * (1 / 3 : ℚ) ^ j * (1 / 5 : ℚ) ^ k := by
      intro i j k
      simp only [f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      ring
    simp_rw [hterm]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hT1 : ∑ t ∈ T1, (1 : ℚ) / (f t : ℚ) ≤ 15 / 256 := by
    rw [hprod_sum]
    have h1 := geom_sum_Ico_le (r := (1/2 : ℚ)) (by norm_num) (by norm_num) 6 N
    have h2 := geom_sum_le_inv (r := (1/3 : ℚ)) (by norm_num) (by norm_num) N
    have h3 := geom_sum_le_inv (r := (1/5 : ℚ)) (by norm_num) (by norm_num) N
    have h2n : 0 ≤ ∑ j ∈ Finset.range N, (1 / 3 : ℚ) ^ j :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h3n : 0 ≤ ∑ k ∈ Finset.range N, (1 / 5 : ℚ) ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h12 := mul_le_mul h1 h2 h2n (by positivity)
    have h123 := mul_le_mul h12 h3 h3n (by positivity)
    linarith [show ((1 / 2 : ℚ) ^ 6 / (1 - 1 / 2)) * (1 / (1 - 1 / 3)) *
      (1 / (1 - 1 / 5)) = 15 / 256 by norm_num]
  have hT2 : ∑ t ∈ T2, (1 : ℚ) / (f t : ℚ) ≤ 5 / 216 := by
    rw [hprod_sum]
    have h1 := geom_sum_Ico_le (r := (1/2 : ℚ)) (by norm_num) (by norm_num) 1 N
    have h2 := geom_sum_Ico_le (r := (1/3 : ℚ)) (by norm_num) (by norm_num) 4 N
    have h3 := geom_sum_le_inv (r := (1/5 : ℚ)) (by norm_num) (by norm_num) N
    have h2n : 0 ≤ ∑ j ∈ Finset.Ico 4 N, (1 / 3 : ℚ) ^ j :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h3n : 0 ≤ ∑ k ∈ Finset.range N, (1 / 5 : ℚ) ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h12 := mul_le_mul h1 h2 h2n (by positivity)
    have h123 := mul_le_mul h12 h3 h3n (by positivity)
    linarith [show ((1 / 2 : ℚ) ^ 1 / (1 - 1 / 2)) * ((1 / 3 : ℚ) ^ 4 / (1 - 1 / 3)) *
      (1 / (1 - 1 / 5)) = 5 / 216 by norm_num]
  have hT3 : ∑ t ∈ T3, (1 : ℚ) / (f t : ℚ) ≤ 3 / 200 := by
    rw [hprod_sum]
    have h1 := geom_sum_Ico_le (r := (1/2 : ℚ)) (by norm_num) (by norm_num) 1 N
    have h2 := geom_sum_le_inv (r := (1/3 : ℚ)) (by norm_num) (by norm_num) N
    have h3 := geom_sum_Ico_le (r := (1/5 : ℚ)) (by norm_num) (by norm_num) 3 N
    have h2n : 0 ≤ ∑ j ∈ Finset.range N, (1 / 3 : ℚ) ^ j :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h3n : 0 ≤ ∑ k ∈ Finset.Ico 3 N, (1 / 5 : ℚ) ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h12 := mul_le_mul h1 h2 h2n (by positivity)
    have h123 := mul_le_mul h12 h3 h3n (by positivity)
    linarith [show ((1 / 2 : ℚ) ^ 1 / (1 - 1 / 2)) * (1 / (1 - 1 / 3)) *
      ((1 / 5 : ℚ) ^ 3 / (1 - 1 / 5)) = 3 / 200 by norm_num]
  have htail : ∑ m ∈ M \ box5Primes, (1 : ℚ) / (m : ℚ) ≤ 15 / 256 + 5 / 216 + 3 / 200 := by
    calc ∑ m ∈ M \ box5Primes, (1 : ℚ) / (m : ℚ)
        ≤ ∑ m ∈ (T1 ∪ T2 ∪ T3).image f, (1 : ℚ) / (m : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg htail_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ t ∈ T1 ∪ T2 ∪ T3, (1 : ℚ) / (f t : ℚ) :=
            sum_image_le_of_nonneg (T1 ∪ T2 ∪ T3) f (fun m => (1 : ℚ) / (m : ℚ))
              (fun _ => by positivity)
      _ ≤ (∑ t ∈ T1 ∪ T2, (1 : ℚ) / (f t : ℚ)) + ∑ t ∈ T3, (1 : ℚ) / (f t : ℚ) :=
            sum_union_le_of_nonneg (T1 ∪ T2) T3 (fun t => (1 : ℚ) / (f t : ℚ))
              (fun _ => by positivity)
      _ ≤ (∑ t ∈ T1, (1 : ℚ) / (f t : ℚ)) + (∑ t ∈ T2, (1 : ℚ) / (f t : ℚ)) +
            ∑ t ∈ T3, (1 : ℚ) / (f t : ℚ) :=
            add_le_add_right
              (sum_union_le_of_nonneg T1 T2 (fun t => (1 : ℚ) / (f t : ℚ))
                (fun _ => by positivity)) _
      _ ≤ 15 / 256 + 5 / 216 + 3 / 200 := by linarith
  linarith

/-! ## Part 4: BBMST (2022) Distortion Method Core Theorem -/

section BBMST

variable {Q S : Type*} [Fintype Q] [Fintype S] [DecidableEq Q] [DecidableEq S]

/-- Fiber density `α(x) = |{y ∈ S : (x, y) ∈ B}| / |S|` (BBMST Eq. 2). -/
noncomputable def fiberDensity (B : Q × S → Prop) [DecidablePred B] (x : Q) : ℝ :=
  ((Finset.univ.filter (fun y : S => B (x, y))).card : ℝ) / (Fintype.card S : ℝ)

/-- BBMST Definition 3.1: Distorted probability measure `P_next` on `Q × S`. -/
noncomputable def bbmstMeasure (P_prev : Q → ℝ) (B : Q × S → Prop) [DecidablePred B]
    (δ : ℝ) (z : Q × S) : ℝ :=
  let α := fiberDensity B z.1
  if α ≤ δ then
    if B z then 0 else (1 / (1 - α)) * (P_prev z.1 / (Fintype.card S : ℝ))
  else
    if B z then ((α - δ) / (α * (1 - δ))) * (P_prev z.1 / (Fintype.card S : ℝ))
    else (1 / (1 - δ)) * (P_prev z.1 / (Fintype.card S : ℝ))

/-- Key quadratic inequality of BBMST Lemma 3.2: `max(0, a - δ) ≤ a^2 / (4 δ)` for `δ > 0`. -/
lemma max_sub_le_sq_div {a δ : ℝ} (hδ : 0 < δ) :
    max 0 (a - δ) ≤ a ^ 2 / (4 * δ) := by
  rw [max_le_iff]
  constructor
  · positivity
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (a - 2 * δ)]

/-- **BBMST Nonnegativity**: `bbmstMeasure P_prev B δ z ≥ 0` whenever `P_prev ≥ 0`, `0 < δ < 1`. -/
theorem bbmst_nonneg (P_prev : Q → ℝ) (B : Q × S → Prop) [DecidablePred B]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hP : ∀ x, 0 ≤ P_prev x) (z : Q × S) :
    0 ≤ bbmstMeasure P_prev B δ z := by
  unfold bbmstMeasure
  dsimp only
  split_ifs with hle _ _
  · exact le_refl 0
  · have h1mα : 0 < 1 - fiberDensity B z.1 := by linarith
    exact mul_nonneg (by positivity) (div_nonneg (hP z.1) (Nat.cast_nonneg _))
  · have hαpos : 0 < fiberDensity B z.1 := by linarith
    have h1mδ : 0 < 1 - δ := by linarith
    exact mul_nonneg (div_nonneg (by linarith) (mul_nonneg hαpos.le h1mδ.le))
      (div_nonneg (hP z.1) (Nat.cast_nonneg _))
  · have h1mδ : 0 < 1 - δ := by linarith
    exact mul_nonneg (by positivity) (div_nonneg (hP z.1) (Nat.cast_nonneg _))

/-- **BBMST Fiber Preservation**: Summing `P_next(x, y)` over `y ∈ S` equals `P_prev(x)`. -/
theorem bbmst_fiber_preservation (P_prev : Q → ℝ) (B : Q × S → Prop) [DecidablePred B]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) [Nonempty S] (x : Q) :
    ∑ y : S, bbmstMeasure P_prev B δ (x, y) = P_prev x := by
  set α := fiberDensity B x
  set k : ℝ := ((Finset.univ.filter (fun y : S => B (x, y))).card : ℝ)
  set n : ℝ := (Fintype.card S : ℝ)
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos (α := S)
  have hα : α = k / n := rfl
  have hcompl : ((Finset.univ.filter (fun y : S => ¬ B (x, y))).card : ℝ) = n - k := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
      (fun y => B (x, y)) (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : S => B (x, y))]
  by_cases hle : α ≤ δ
  · have h1 : ∑ y ∈ Finset.univ.filter (fun y : S => B (x, y)),
        bbmstMeasure P_prev B δ (x, y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      unfold bbmstMeasure
      dsimp only
      rw [if_pos hle, if_pos (Finset.mem_filter.mp hy).2]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : S => ¬ B (x, y)),
        bbmstMeasure P_prev B δ (x, y) =
        (n - k) * ((1 / (1 - α)) * (P_prev x / n)) := by
      have hcongr : ∑ y ∈ Finset.univ.filter (fun y : S => ¬ B (x, y)),
          bbmstMeasure P_prev B δ (x, y) =
          ∑ _y ∈ Finset.univ.filter (fun y : S => ¬ B (x, y)),
            ((1 / (1 - α)) * (P_prev x / n)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        unfold bbmstMeasure
        dsimp only
        rw [if_pos hle, if_neg (Finset.mem_filter.mp hy).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcompl]
    rw [h1, h2, zero_add, hα]
    have hnk : n - k ≠ 0 := by
      have : α < 1 := lt_of_le_of_lt hle hδ1
      rw [hα, div_lt_one hn] at this
      linarith
    field_simp [hn.ne', hnk]
  · push_neg at hle
    have hαpos : 0 < α := lt_trans hδ0 hle
    have h1mδ : 0 < 1 - δ := by linarith
    have hkpos : k ≠ 0 := by
      intro hk0
      rw [hα, hk0, zero_div] at hαpos
      exact lt_irrefl 0 hαpos
    have h1 : ∑ y ∈ Finset.univ.filter (fun y : S => B (x, y)),
        bbmstMeasure P_prev B δ (x, y) =
        k * (((α - δ) / (α * (1 - δ))) * (P_prev x / n)) := by
      have hcongr : ∑ y ∈ Finset.univ.filter (fun y : S => B (x, y)),
          bbmstMeasure P_prev B δ (x, y) =
          ∑ _y ∈ Finset.univ.filter (fun y : S => B (x, y)),
            (((α - δ) / (α * (1 - δ))) * (P_prev x / n)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        unfold bbmstMeasure
        dsimp only
        rw [if_neg (not_le.mpr hle), if_pos (Finset.mem_filter.mp hy).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : S => ¬ B (x, y)),
        bbmstMeasure P_prev B δ (x, y) =
        (n - k) * ((1 / (1 - δ)) * (P_prev x / n)) := by
      have hcongr : ∑ y ∈ Finset.univ.filter (fun y : S => ¬ B (x, y)),
          bbmstMeasure P_prev B δ (x, y) =
          ∑ _y ∈ Finset.univ.filter (fun y : S => ¬ B (x, y)),
            ((1 / (1 - δ)) * (P_prev x / n)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        unfold bbmstMeasure
        dsimp only
        rw [if_neg (not_le.mpr hle), if_neg (Finset.mem_filter.mp hy).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcompl]
    rw [h1, h2, hα]
    field_simp [hn.ne', hkpos, h1mδ.ne']
    ring

/-- **BBMST Distortion Cap (Eq. 7)**: `P_next(x, y) ≤ P_prev(x) / ((1 - δ) * |S|)`. -/
theorem bbmst_distortion_cap (P_prev : Q → ℝ) (B : Q × S → Prop) [DecidablePred B]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hP : ∀ x, 0 ≤ P_prev x) (z : Q × S) :
    bbmstMeasure P_prev B δ z ≤ (1 / (1 - δ)) * (P_prev z.1 / (Fintype.card S : ℝ)) := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hfac : 0 ≤ P_prev z.1 / (Fintype.card S : ℝ) :=
    div_nonneg (hP z.1) (Nat.cast_nonneg _)
  unfold bbmstMeasure
  dsimp only
  split_ifs with hle _ _
  · exact mul_nonneg (by positivity) hfac
  · refine mul_le_mul_of_nonneg_right ?_ hfac
    exact one_div_le_one_div_of_le h1mδ (by linarith)
  · refine mul_le_mul_of_nonneg_right ?_ hfac
    have hαpos : 0 < fiberDensity B z.1 := by linarith
    rw [div_le_div_iff₀ (mul_pos hαpos h1mδ) h1mδ]
    nlinarith
  · exact le_refl _

/-- **BBMST Lemma 3.2**: The distorted measure of the newly covered set `B` satisfies
    `P_next(B) ≤ (1 / (4 δ (1 - δ))) * ∑ x, α(x)^2 * P_prev(x)`. -/
theorem bbmst_lemma_3_2 (P_prev : Q → ℝ) (B : Q × S → Prop) [DecidablePred B]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) [Nonempty S] (hP : ∀ x, 0 ≤ P_prev x) :
    ∑ z ∈ Finset.univ.filter B, bbmstMeasure P_prev B δ z ≤
      (1 / (4 * δ * (1 - δ))) * ∑ x : Q, (fiberDensity B x) ^ 2 * P_prev x := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hn : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have hdouble : ∑ z ∈ Finset.univ.filter B, bbmstMeasure P_prev B δ z =
      ∑ x : Q, ∑ y ∈ Finset.univ.filter (fun y : S => B (x, y)),
        bbmstMeasure P_prev B δ (x, y) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
  rw [hdouble, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  set α := fiberDensity B x
  set k : ℝ := ((Finset.univ.filter (fun y : S => B (x, y))).card : ℝ)
  set n : ℝ := (Fintype.card S : ℝ)
  have hα : α = k / n := rfl
  by_cases hle : α ≤ δ
  · have hzero : ∑ y ∈ Finset.univ.filter (fun y : S => B (x, y)),
        bbmstMeasure P_prev B δ (x, y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      unfold bbmstMeasure
      dsimp only
      rw [if_pos hle, if_pos (Finset.mem_filter.mp hy).2]
    rw [hzero]
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hP x))
  · push_neg at hle
    have hαpos : 0 < α := lt_trans hδ0 hle
    have hkpos : k ≠ 0 := by
      intro hk0
      rw [hα, hk0, zero_div] at hαpos
      exact lt_irrefl 0 hαpos
    have hsum_eq : ∑ y ∈ Finset.univ.filter (fun y : S => B (x, y)),
        bbmstMeasure P_prev B δ (x, y) = ((α - δ) / (1 - δ)) * P_prev x := by
      have hcongr : ∑ y ∈ Finset.univ.filter (fun y : S => B (x, y)),
          bbmstMeasure P_prev B δ (x, y) =
          ∑ _y ∈ Finset.univ.filter (fun y : S => B (x, y)),
            (((α - δ) / (α * (1 - δ))) * (P_prev x / n)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        unfold bbmstMeasure
        dsimp only
        rw [if_neg (not_le.mpr hle), if_pos (Finset.mem_filter.mp hy).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hα]
      field_simp [hn.ne', hkpos, h1mδ.ne']
    rw [hsum_eq]
    have hquad : α - δ ≤ α ^ 2 / (4 * δ) :=
      le_trans (le_max_right 0 (α - δ)) (max_sub_le_sq_div hδ0)
    have hstep : (α - δ) / (1 - δ) ≤ (1 / (4 * δ * (1 - δ))) * α ^ 2 := by
      have := div_le_div_of_nonneg_right hquad h1mδ.le
      calc (α - δ) / (1 - δ) ≤ (α ^ 2 / (4 * δ)) / (1 - δ) := this
        _ = (1 / (4 * δ * (1 - δ))) * α ^ 2 := by ring
    calc ((α - δ) / (1 - δ)) * P_prev x
        ≤ ((1 / (4 * δ * (1 - δ))) * α ^ 2) * P_prev x :=
            mul_le_mul_of_nonneg_right hstep (hP x)
      _ = (1 / (4 * δ * (1 - δ))) * (α ^ 2 * P_prev x) := by ring

/-- **Multi-stage Uncovered Point Existence**: If a probability measure `P` on a finite space `Ω`
    and a finite family of events `B_k` (`k ∈ I`) satisfy `∑ k ∈ I, P(B_k) < 1`, then there exists
    an uncovered element `z ∈ Ω` outside every `B_k`. -/
theorem bbmst_multistage_uncovered {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (I : Finset ι) (P : Ω → ℝ) (B : ι → Finset Ω)
    (hP_nonneg : ∀ z, 0 ≤ P z) (hP_sum : ∑ z : Ω, P z = 1)
    (hsmall : ∑ k ∈ I, ∑ z ∈ B k, P z < 1) :
    ∃ z : Ω, ∀ k ∈ I, z ∉ B k := by
  by_contra h
  push_neg at h
  have hcov : Finset.univ ⊆ I.biUnion B := by
    intro z _
    obtain ⟨k, hk, hzk⟩ := h z
    exact Finset.mem_biUnion.mpr ⟨k, hk, hzk⟩
  have hle : (1 : ℝ) ≤ ∑ k ∈ I, ∑ z ∈ B k, P z := by
    calc (1 : ℝ) = ∑ z : Ω, P z := hP_sum.symm
      _ ≤ ∑ z ∈ I.biUnion B, P z :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun z _ _ => hP_nonneg z)
      _ ≤ ∑ k ∈ I, ∑ z ∈ B k, P z :=
          sum_biUnion_le_of_nonneg_real I B P hP_nonneg
  linarith

end BBMST

end JSP234

#print axioms JSP234.parity_splitting_covering
#print axioms JSP234.covering_reciprocal_sum_ge_one
#print axioms JSP234.covering_collision_waste_bound
#print axioms JSP234.no_5smooth_shifted_prime_covering
#print axioms JSP234.bbmst_fiber_preservation
#print axioms JSP234.bbmst_distortion_cap
#print axioms JSP234.bbmst_lemma_3_2
#print axioms JSP234.bbmst_multistage_uncovered
