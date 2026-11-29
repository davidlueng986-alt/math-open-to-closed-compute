import Mathlib

/-!
# Erdős Problem #272 (JSP-000233) — Wave 13: All-N Unbounded-Size One-Miss Starred Bound

This file formalizes a complete, elementary, all-`N`, unbounded-set-size proof of the
**One-Miss Starred Bound** for Erdős Problem #272 (Simonovits–Sós conjecture on
arithmetic-progression-intersecting families), together with the **Exact Starred Bound**
(Szabó's bound for all starred families), the **Quantitative M-Loss Bound**, and
**All-N Near-Starred Closure**:

1. **Elementary Totient Sum Bound (`four_mul_Phi_ge`)**:
   For all `R ≥ 1`, `4 * ∑_{r=1}^R φ(r) ≥ R^2 + 2R`, proved purely elementarily
   via mod-6 block bounds, the Dirichlet-gcd identity `∑_{d=1}^R Φ(⌊R/d⌋) = R(R+1)/2`,
   rational telescoping `36 * ∑_{d=2}^R ⌊R/d⌋^2 ≤ 25 R^2`, and finite verification for `R < 125`.
2. **Staircase Defect-One Inequality (`staircase_defect_one`)**:
   For any finite set `S ⊆ {(l, r) ∈ ℕ² : l + r ≥ 3}`,
   `S.card ≤ (primBad S).card + (if ∃ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2 then 1 else 0)`.
3. **Private Bad Pair Theorem (`private_bad_pair`)**:
   In any well-intersecting family `F` on `Finset.range N`, every non-AP member `z ∈ starFamily F u`
   contains a bad pair `{x, y} ⊆ z \ {u}` (meaning `{u, x, y}` is not a 3-AP) that lies in
   no other member of `starFamily F u`.
4. **M-Hitting Double-Count (`double_count_D_le_M` + `centered_five_hits_M_twice`)**:
   If `B ∈ missFamily F u` and `M = ((Finset.range N).erase u) \ B`, then every difference `d`
   supporting a centered 5-AP `{u - 2d, u - d, u, u + d, u + 2d}` inside some `P ∈ starFamily F u`
   must satisfy `|M ∩ {u - 2d, u - d, u + d, u + 2d}| ≥ 2`, yielding at most `|M|` such differences.
5. **Main All-N Unbounded-Size Theorems**:
   - `exact_starred_bound`: `|F_u| ≤ C(N, 2) + 1 + min(u, N - 1 - u) / 2`.
   - `exact_starred_bound_szabo`: `|F_u| ≤ C(N, 2) + 1 + (N - 1) / 4`.
   - `onemiss_starred_bound_sharp`: `|F_u| + k ≤ C(N, 2) + min(k, min(u, N - 1 - u) / 2)`
     where `k = N - 1 - |B|`.
   - `onemiss_starred_bound`: If `F_{\bar u}` is nonempty, then `|F_u| ≤ C(N, 2)`.
   - `near_starred_closure`: If `1 ≤ |F_{\bar u}| ≤ 1 + (N - 1) / 4`, then
     `|F| ≤ C(N, 2) + 1 + (N - 1) / 4`.
   - `single_miss_closure`: If `|F_{\bar u}| = 1`, then `|F| ≤ C(N, 2) + 1`.
-/

namespace Erdos272OneMissW13

open Finset

/-! ## Section 0: Core Definitions -/

/-- A finite set of natural numbers is a nonempty arithmetic progression. -/
def IsNonemptyAP (S : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧ S = (Finset.range k).image (fun i => a + i * d)

/-- A family `F` of subsets of `Finset.range N` is well-intersecting if every pair of
distinct members intersects in a nonempty arithmetic progression. -/
def WellIntersecting (N : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Finset.range N) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → IsNonemptyAP (A ∩ B))

/-- The starred subfamily of `F` consisting of sets containing `u`. -/
def starFamily (F : Finset (Finset ℕ)) (u : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∈ A)

/-- The miss subfamily of `F` consisting of sets not containing `u`. -/
def missFamily (F : Finset (Finset ℕ)) (u : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∉ A)

lemma card_star_add_miss (F : Finset (Finset ℕ)) (u : ℕ) :
    (starFamily F u).card + (missFamily F u).card = F.card := by
  simpa [starFamily, missFamily] using
    Finset.filter_card_add_filter_neg_card_eq_card (s := F) (p := fun A => u ∈ A)

/-! ## Section 1: Elementary Totient Sum Bound (`4 * Phi R ≥ R^2 + 2R`) -/

/-- Euler totient via `Nat.gcd` on `Finset.range n`. -/
def myPhi (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun a => Nat.gcd a n = 1)).card

/-- Fast list-based totient for instant kernel `decide` verification. -/
def myPhiFast (n : ℕ) : ℕ :=
  ((List.range n).filter (fun a => decide (Nat.gcd a n = 1))).length

lemma myPhi_eq_fast (n : ℕ) : myPhi n = myPhiFast n := by
  unfold myPhi myPhiFast
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext a
  simp

/-- Cumulative totient sum `Φ(R) = ∑_{r=1}^R φ(r)`. -/
def Phi (R : ℕ) : ℕ :=
  (Finset.Icc 1 R).sum myPhi

lemma myPhi_one : myPhi 1 = 1 := by
  rw [myPhi_eq_fast]; decide

lemma myPhi_two : myPhi 2 = 1 := by
  rw [myPhi_eq_fast]; decide

lemma myPhi_le (n : ℕ) : myPhi n ≤ n := by
  calc myPhi n ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

lemma myPhi_le_pred (n : ℕ) (hn : 2 ≤ n) : myPhi n ≤ n - 1 := by
  have hsub : (Finset.range n).filter (fun a => Nat.gcd a n = 1) ⊆ (Finset.range n).erase 0 := by
    intro a ha
    simp only [mem_filter, mem_range, mem_erase] at ha ⊢
    refine ⟨?_, ha.1⟩
    intro h0
    subst h0
    simp only [Nat.gcd_zero_left] at ha
    omega
  calc myPhi n ≤ ((Finset.range n).erase 0).card := Finset.card_le_card hsub
    _ = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]

lemma myPhi_two_mul_le (k : ℕ) : myPhi (2 * k) ≤ k := by
  have hinj : Set.InjOn (fun a => a / 2)
      (((Finset.range (2 * k)).filter (fun a => Nat.gcd a (2 * k) = 1)) : Set ℕ) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_filter, mem_range] at ha hb
    have ha_odd : a % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ a := by omega
      have h2k : 2 ∣ 2 * k := ⟨k, rfl⟩
      have hdvd : 2 ∣ Nat.gcd a (2 * k) := Nat.dvd_gcd h2 h2k
      rw [ha.2] at hdvd
      omega
    have hb_odd : b % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ b := by omega
      have h2k : 2 ∣ 2 * k := ⟨k, rfl⟩
      have hdvd : 2 ∣ Nat.gcd b (2 * k) := Nat.dvd_gcd h2 h2k
      rw [hb.2] at hdvd
      omega
    omega
  have hmaps : Set.MapsTo (fun a => a / 2)
      (((Finset.range (2 * k)).filter (fun a => Nat.gcd a (2 * k) = 1)) : Set ℕ)
      ((Finset.range k) : Set ℕ) := by
    intro a ha
    simp only [mem_coe, mem_filter, mem_range] at ha ⊢
    omega
  calc myPhi (2 * k) ≤ (Finset.range k).card :=
        Finset.card_le_card_of_injOn (fun a => a / 2) hmaps hinj
    _ = k := Finset.card_range k

lemma myPhi_three_mul_le (k : ℕ) : myPhi (3 * k) ≤ 2 * k := by
  let S := (Finset.range (3 * k)).filter (fun a => Nat.gcd a (3 * k) = 1)
  let T := (Finset.range k).image (fun j => 3 * j)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha hT
    simp only [S, mem_filter, mem_range] at ha
    simp only [T, mem_image, mem_range] at hT
    rcases hT with ⟨j, _, rfl⟩
    have h3 : 3 ∣ 3 * j := ⟨j, rfl⟩
    have h3k : 3 ∣ 3 * k := ⟨k, rfl⟩
    have hdvd : 3 ∣ Nat.gcd (3 * j) (3 * k) := Nat.dvd_gcd h3 h3k
    rw [ha.2] at hdvd
    omega
  have hunion : S ∪ T ⊆ Finset.range (3 * k) := by
    intro a ha
    simp only [mem_union, S, T, mem_filter, mem_image, mem_range] at ha ⊢
    rcases ha with ⟨h, _⟩ | ⟨j, hj, rfl⟩
    · exact h
    · omega
  have hTcard : T.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hle : S.card + T.card ≤ 3 * k := by
    calc S.card + T.card = (S ∪ T).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range (3 * k)).card := Finset.card_le_card hunion
      _ = 3 * k := Finset.card_range (3 * k)
  omega

lemma myPhi_six_mul_le (k : ℕ) : myPhi (6 * k) ≤ 2 * k := by
  let f : ℕ → ℕ := fun a => 2 * (a / 6) + if a % 6 = 1 then 0 else 1
  have hmod : ∀ a, Nat.gcd a (6 * k) = 1 → a % 6 = 1 ∨ a % 6 = 5 := by
    intro a hg
    have h2 : ¬ (2 ∣ a) := by
      intro h
      have hd := Nat.dvd_gcd h ⟨3 * k, by ring⟩
      rw [hg] at hd
      omega
    have h3 : ¬ (3 ∣ a) := by
      intro h
      have hd := Nat.dvd_gcd h ⟨2 * k, by ring⟩
      rw [hg] at hd
      omega
    omega
  have hinj : Set.InjOn f
      (((Finset.range (6 * k)).filter (fun a => Nat.gcd a (6 * k) = 1)) : Set ℕ) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_filter, mem_range] at ha hb
    have ha6 := hmod a ha.2
    have hb6 := hmod b hb.2
    dsimp [f] at hab
    rcases ha6 with ha1 | ha5 <;> rcases hb6 with hb1 | hb5 <;>
      simp [ha1, ha5, hb1, hb5] at hab <;> omega
  have hmaps : Set.MapsTo f
      (((Finset.range (6 * k)).filter (fun a => Nat.gcd a (6 * k) = 1)) : Set ℕ)
      ((Finset.range (2 * k)) : Set ℕ) := by
    intro a ha
    simp only [mem_coe, mem_filter, mem_range] at ha ⊢
    dsimp [f]
    split_ifs <;> omega
  calc myPhi (6 * k) ≤ (Finset.range (2 * k)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = 2 * k := Finset.card_range (2 * k)

lemma Phi_succ (n : ℕ) : Phi (n + 1) = Phi n + myPhi (n + 1) := by
  unfold Phi
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [h, Finset.sum_insert]
  · ring
  · simp only [mem_Icc]
    omega

lemma Phi_six_mul_le (q : ℕ) : Phi (6 * q) ≤ 12 * q * q := by
  induction q with
  | zero =>
    simp [Phi]
  | succ q ih =>
    have hstep : Phi (6 * (q + 1)) = Phi (6 * q) + myPhi (6 * q + 1) + myPhi (6 * q + 2) +
        myPhi (6 * q + 3) + myPhi (6 * q + 4) + myPhi (6 * q + 5) + myPhi (6 * q + 6) := by
      rw [show 6 * (q + 1) = (6 * q + 5) + 1 by ring, Phi_succ,
          show 6 * q + 5 = (6 * q + 4) + 1 by ring, Phi_succ,
          show 6 * q + 4 = (6 * q + 3) + 1 by ring, Phi_succ,
          show 6 * q + 3 = (6 * q + 2) + 1 by ring, Phi_succ,
          show 6 * q + 2 = (6 * q + 1) + 1 by ring, Phi_succ,
          Phi_succ]
    have b1 : myPhi (6 * q + 1) ≤ 6 * q + 1 := myPhi_le (6 * q + 1)
    have b2 : myPhi (6 * q + 2) ≤ 3 * q + 1 := by
      simpa [show 2 * (3 * q + 1) = 6 * q + 2 by ring] using myPhi_two_mul_le (3 * q + 1)
    have b3 : myPhi (6 * q + 3) ≤ 4 * q + 2 := by
      simpa [show 3 * (2 * q + 1) = 6 * q + 3 by ring, show 2 * (2 * q + 1) = 4 * q + 2 by ring]
        using myPhi_three_mul_le (2 * q + 1)
    have b4 : myPhi (6 * q + 4) ≤ 3 * q + 2 := by
      simpa [show 2 * (3 * q + 2) = 6 * q + 4 by ring] using myPhi_two_mul_le (3 * q + 2)
    have b5 : myPhi (6 * q + 5) ≤ 6 * q + 4 := myPhi_le_pred (6 * q + 5) (by omega)
    have b6 : myPhi (6 * q + 6) ≤ 2 * q + 2 := by
      simpa [show 6 * (q + 1) = 6 * q + 6 by ring, show 2 * (q + 1) = 2 * q + 2 by ring]
        using myPhi_six_mul_le (q + 1)
    nlinarith

lemma three_mul_Phi_le (m : ℕ) : 3 * Phi m ≤ m * m + 3 * m := by
  set q := m / 6
  set r := m % 6
  have hm : m = 6 * q + r := by omega
  have hr : r < 6 := Nat.mod_lt m (by omega)
  have hbase : Phi (6 * q) ≤ 12 * q * q := Phi_six_mul_le q
  have b1 : myPhi (6 * q + 1) ≤ 6 * q + 1 := myPhi_le (6 * q + 1)
  have b2 : myPhi (6 * q + 2) ≤ 3 * q + 1 := by
    simpa [show 2 * (3 * q + 1) = 6 * q + 2 by ring] using myPhi_two_mul_le (3 * q + 1)
  have b3 : myPhi (6 * q + 3) ≤ 4 * q + 2 := by
    simpa [show 3 * (2 * q + 1) = 6 * q + 3 by ring, show 2 * (2 * q + 1) = 4 * q + 2 by ring]
      using myPhi_three_mul_le (2 * q + 1)
  have b4 : myPhi (6 * q + 4) ≤ 3 * q + 2 := by
    simpa [show 2 * (3 * q + 2) = 6 * q + 4 by ring] using myPhi_two_mul_le (3 * q + 2)
  have b5 : myPhi (6 * q + 5) ≤ 6 * q + 4 := myPhi_le_pred (6 * q + 5) (by omega)
  rw [hm]
  interval_cases r
  · simp only [add_zero]; nlinarith
  · rw [Phi_succ]; nlinarith
  · rw [show 6 * q + 2 = (6 * q + 1) + 1 by omega, Phi_succ, Phi_succ]; nlinarith
  · rw [show 6 * q + 3 = (6 * q + 2) + 1 by omega, Phi_succ,
        show 6 * q + 2 = (6 * q + 1) + 1 by omega, Phi_succ, Phi_succ]; nlinarith
  · rw [show 6 * q + 4 = (6 * q + 3) + 1 by omega, Phi_succ,
        show 6 * q + 3 = (6 * q + 2) + 1 by omega, Phi_succ,
        show 6 * q + 2 = (6 * q + 1) + 1 by omega, Phi_succ, Phi_succ]; nlinarith
  · rw [show 6 * q + 5 = (6 * q + 4) + 1 by omega, Phi_succ,
        show 6 * q + 4 = (6 * q + 3) + 1 by omega, Phi_succ,
        show 6 * q + 3 = (6 * q + 2) + 1 by omega, Phi_succ,
        show 6 * q + 2 = (6 * q + 1) + 1 by omega, Phi_succ, Phi_succ]; nlinarith

/-- Fast tail-recursive verifier for finite `Phi` inequalities using `myPhiFast`. -/
def checkPhiRange (bound : ℕ) (pred : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, cur =>
    let r := bound - steps
    let next := cur + myPhiFast r
    pred r next && checkPhiRange bound pred steps next

lemma checkPhiRange_sound (bound : ℕ) (pred : ℕ → ℕ → Bool) :
    ∀ steps cur, cur = Phi (bound - steps) → steps ≤ bound →
      checkPhiRange bound pred steps cur = true →
      ∀ r, bound - steps < r → r ≤ bound → pred r (Phi r) = true := by
  intro steps
  induction steps with
  | zero =>
    intro _ _ _ _ r h1 h2
    omega
  | succ s ih =>
    intro cur hcur hs hok r h1 h2
    unfold checkPhiRange at hok
    simp only [Bool.and_eq_true] at hok
    have hstep : bound - s = (bound - (s + 1)) + 1 := by omega
    have hnext : cur + myPhiFast (bound - s) = Phi (bound - s) := by
      rw [← myPhi_eq_fast, hcur, hstep, Phi_succ]
    by_cases hr : r = bound - s
    · subst hr
      rw [← hnext]
      exact hok.1
    · exact ih (cur + myPhiFast (bound - s)) hnext (by omega) hok.2 r (by omega) h2

lemma check_upper_small :
    checkPhiRange 95 (fun m phiM => decide (32 * phiM ≤ 11 * m * m + 45)) 95 0 = true := by
  decide

lemma thirtytwo_mul_Phi_le (m : ℕ) : 32 * Phi m ≤ 11 * m * m + 45 := by
  by_cases hm : m = 0
  · subst hm; simp [Phi]
  · by_cases h96 : m ≤ 95
    · have h := checkPhiRange_sound 95 (fun k phiK => decide (32 * phiK ≤ 11 * k * k + 45))
        95 0 (by simp [Phi]) (by omega) check_upper_small m (by omega) h96
      exact of_decide_eq_true h
    · have h3 := three_mul_Phi_le m
      nlinarith

/-- Dirichlet-gcd identity: `2 * ∑_{d=1}^R Φ(⌊R/d⌋) = R * (R + 1)`. -/
lemma dirichlet_Phi_identity (R : ℕ) :
    2 * (Finset.Icc 1 R).sum (fun d => Phi (R / d)) = R * (R + 1) := by
  let P := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => p.1 ≤ p.2)
  have hPcard : 2 * P.card = R * (R + 1) := by
    have hsum : P.card = (Finset.Icc 1 R).sum (fun b => b) := by
      have hbi : P = (Finset.Icc 1 R).biUnion (fun b => (Finset.Icc 1 b).image (fun a => (a, b))) := by
        ext ⟨a, b⟩
        simp only [P, mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image]
        constructor
        · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, hbR⟩⟩, hab⟩
          exact ⟨b, ⟨hb1, hbR⟩, a, ⟨ha1, hab⟩, rfl⟩
        · rintro ⟨b', ⟨hb1, hbR⟩, a', ⟨ha1, hab⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, hbR⟩⟩, hab⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun b hb => ?_)
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        simp only [Nat.card_Icc]
        simp only [mem_Icc] at hb
        omega
      · intro b1 _ b2 _ hne
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).2.symm
    rw [hsum]
    clear hsum P
    induction R with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      nlinarith
  have hpart : P.card = (Finset.Icc 1 R).sum (fun d => (P.filter (fun p => Nat.gcd p.1 p.2 = d)).card) := by
    have hbi : P = (Finset.Icc 1 R).biUnion (fun d => P.filter (fun p => Nat.gcd p.1 p.2 = d)) := by
      ext p
      simp only [mem_biUnion, mem_filter, mem_Icc]
      constructor
      · intro hp
        have hp' := hp
        simp only [P, mem_filter, mem_product, mem_Icc] at hp'
        have hgpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
        have hgle : Nat.gcd p.1 p.2 ≤ p.1 := Nat.gcd_le_left p.2 (by omega)
        exact ⟨Nat.gcd p.1 p.2, ⟨hgpos, by omega⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro d1 _ d2 _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)
  have hfiber : ∀ d ∈ Finset.Icc 1 R, (P.filter (fun p => Nat.gcd p.1 p.2 = d)).card = Phi (R / d) := by
    intro d hd
    simp only [mem_Icc] at hd
    let Q := ((Finset.Icc 1 (R / d)) ×ˢ (Finset.Icc 1 (R / d))).filter
      (fun q => q.1 ≤ q.2 ∧ Nat.gcd q.1 q.2 = 1)
    have hbij : (P.filter (fun p => Nat.gcd p.1 p.2 = d)).card = Q.card := by
      refine Finset.card_bij (fun p _ => (p.1 / d, p.2 / d)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Q, mem_filter, mem_product, mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨⟨ha1, _⟩, ⟨_, hbR⟩⟩, hab⟩, hgcd⟩
        have hd1 : d ∣ p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
        have hd2 : d ∣ p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
        have hq1 : 1 ≤ p.1 / d := by
          rcases hd1 with ⟨k, hk⟩
          have : k ≥ 1 := by nlinarith
          rw [hk, Nat.mul_div_cancel_left k (by omega)]
          exact this
        have hq2 : p.2 / d ≤ R / d := Nat.div_le_div_right hbR
        have hq12 : p.1 / d ≤ p.2 / d := Nat.div_le_div_right hab
        have hcop : Nat.gcd (p.1 / d) (p.2 / d) = 1 := by
          have hm : Nat.gcd (d * (p.1 / d)) (d * (p.2 / d)) = d * Nat.gcd (p.1 / d) (p.2 / d) :=
            Nat.gcd_mul_left d (p.1 / d) (p.2 / d)
          rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2, hgcd] at hm
          nlinarith
        exact ⟨⟨⟨hq1, by omega⟩, ⟨by omega, hq2⟩⟩, hq12, hcop⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [mem_filter] at hp1 hp2
        have hd11 : d ∣ p1.1 := hp1.2 ▸ Nat.gcd_dvd_left p1.1 p1.2
        have hd12 : d ∣ p1.2 := hp1.2 ▸ Nat.gcd_dvd_right p1.1 p1.2
        have hd21 : d ∣ p2.1 := hp2.2 ▸ Nat.gcd_dvd_left p2.1 p2.2
        have hd22 : d ∣ p2.2 := hp2.2 ▸ Nat.gcd_dvd_right p2.1 p2.2
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        ext
        · calc p1.1 = d * (p1.1 / d) := (Nat.mul_div_cancel' hd11).symm
            _ = d * (p2.1 / d) := by rw [h1]
            _ = p2.1 := Nat.mul_div_cancel' hd21
        · calc p1.2 = d * (p1.2 / d) := (Nat.mul_div_cancel' hd12).symm
            _ = d * (p2.2 / d) := by rw [h2]
            _ = p2.2 := Nat.mul_div_cancel' hd22
      · intro q hq
        simp only [Q, mem_filter, mem_product, mem_Icc] at hq
        rcases hq with ⟨⟨⟨hx1, _⟩, ⟨hy1, hyR⟩⟩, hxy, hcop⟩
        refine ⟨(d * q.1, d * q.2), ?_, ?_⟩
        · simp only [P, mem_filter, mem_product, mem_Icc]
          have hdy : d * q.2 ≤ R := by
            calc d * q.2 ≤ d * (R / d) := Nat.mul_le_mul_left d hyR
              _ ≤ R := Nat.mul_div_le R d
          have hdx : d * q.1 ≤ d * q.2 := Nat.mul_le_mul_left d hxy
          refine ⟨⟨⟨⟨by nlinarith, by omega⟩, ⟨by nlinarith, hdy⟩⟩, hdx⟩, ?_⟩
          rw [Nat.gcd_mul_left, hcop, mul_one]
        · ext
          · exact Nat.mul_div_cancel_left q.1 (by omega)
          · exact Nat.mul_div_cancel_left q.2 (by omega)
    rw [hbij]
    have hQ : Q = (Finset.Icc 1 (R / d)).biUnion (fun y =>
        ((Finset.Icc 1 y).filter (fun x => Nat.gcd x y = 1)).image (fun x => (x, y))) := by
      ext ⟨x, y⟩
      simp only [Q, mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, hyR⟩⟩, hxy, hcop⟩
        exact ⟨y, ⟨hy1, hyR⟩, x, ⟨⟨hx1, hxy⟩, hcop⟩, rfl⟩
      · rintro ⟨y', ⟨hy1, hyR⟩, x', ⟨⟨hx1, hxy⟩, hcop⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx1, by omega⟩, ⟨hy1, hyR⟩⟩, hxy, hcop⟩
    rw [hQ, Finset.card_biUnion]
    · unfold Phi
      refine Finset.sum_congr rfl (fun y hy => ?_)
      simp only [mem_Icc] at hy
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      by_cases hy1 : y = 1
      · subst hy1
        rw [myPhi_one]
        decide
      · unfold myPhi
        congr 1
        ext x
        simp only [mem_filter, mem_Icc, mem_range]
        constructor
        · rintro ⟨⟨_, hxy⟩, hcop⟩
          refine ⟨?_, hcop⟩
          by_contra hge
          have hxe : x = y := by omega
          subst hxe
          rw [Nat.gcd_self] at hcop
          omega
        · rintro ⟨hxy, hcop⟩
          refine ⟨⟨?_, by omega⟩, hcop⟩
          by_contra h0
          have hx0 : x = 0 := by omega
          subst hx0
          rw [Nat.gcd_zero_left] at hcop
          omega
    · intro y1 _ y2 _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm
  rw [← hPcard, hpart]
  congr 1
  exact Finset.sum_congr rfl (fun d hd => (hfiber d hd).symm)

/-- Rational telescoping bound: `36 * ∑_{d=2}^R ⌊R/d⌋^2 ≤ 25 * R^2`. -/
lemma thirty_six_sum_div_sq_le (R : ℕ) :
    36 * (Finset.Icc 2 R).sum (fun d => (R / d) * (R / d)) ≤ 25 * R * R := by
  by_cases hR3 : R ≤ 3
  · interval_cases R <;> decide
  · have hsplit : Finset.Icc 2 R = insert 2 (insert 3 (Finset.Icc 4 R)) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp only [mem_insert, mem_Icc]; omega),
        Finset.sum_insert (by simp only [mem_Icc]; omega)]
    have h2 : 36 * ((R / 2) * (R / 2)) ≤ 9 * R * R := by
      have : 2 * (R / 2) ≤ R := Nat.mul_div_le R 2
      nlinarith
    have h3 : 36 * ((R / 3) * (R / 3)) ≤ 4 * R * R := by
      have : 3 * (R / 3) ≤ R := Nat.mul_div_le R 3
      nlinarith
    have h4 : 3 * (Finset.Icc 4 R).sum (fun d => (R / d) * (R / d)) ≤ R * R := by
      have hq : ((3 * (Finset.Icc 4 R).sum (fun d => (R / d) * (R / d)) : ℕ) : ℚ) ≤
          ((R * R : ℕ) : ℚ) := by
        push_cast
        have hterm : ∀ d ∈ Finset.Icc 4 R,
            ((R / d : ℕ) : ℚ) * ((R / d : ℕ) : ℚ) ≤
            (R : ℚ) * (R : ℚ) * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
          intro d hd
          simp only [mem_Icc] at hd
          have hd_pos : (0 : ℚ) < (d : ℚ) := by positivity
          have hd1_pos : (0 : ℚ) < (d : ℚ) - 1 := by
            have : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd.1
            linarith
          have hdiv : ((R / d : ℕ) : ℚ) * (d : ℚ) ≤ (R : ℚ) := by
            exact_mod_cast Nat.div_mul_le_self R d
          have hdiv_le : ((R / d : ℕ) : ℚ) ≤ (R : ℚ) / (d : ℚ) :=
            (le_div_iff₀ hd_pos).mpr hdiv
          have hsq : ((R / d : ℕ) : ℚ) * ((R / d : ℕ) : ℚ) ≤
              ((R : ℚ) / (d : ℚ)) * ((R : ℚ) / (d : ℚ)) :=
            mul_le_mul hdiv_le hdiv_le (by positivity) (by positivity)
          have hdiff : 1 / ((d : ℚ) - 1) - 1 / (d : ℚ) = 1 / ((d : ℚ) * ((d : ℚ) - 1)) := by
            field_simp
            ring
          rw [hdiff]
          have hcomp : ((R : ℚ) / (d : ℚ)) * ((R : ℚ) / (d : ℚ)) ≤
              (R : ℚ) * (R : ℚ) * (1 / ((d : ℚ) * ((d : ℚ) - 1))) := by
            have h1 : (d : ℚ) * ((d : ℚ) - 1) ≤ (d : ℚ) * (d : ℚ) := by nlinarith
            have h2' : 1 / ((d : ℚ) * (d : ℚ)) ≤ 1 / ((d : ℚ) * ((d : ℚ) - 1)) :=
              one_div_le_one_div_of_le (by positivity) h1
            have h3' : ((R : ℚ) / (d : ℚ)) * ((R : ℚ) / (d : ℚ)) =
                (R : ℚ) * (R : ℚ) * (1 / ((d : ℚ) * (d : ℚ))) := by ring
            rw [h3']
            exact mul_le_mul_of_nonneg_left h2' (by positivity)
          exact le_trans hsq hcomp
        have hsum_le : (Finset.Icc 4 R).sum (fun d => ((R / d : ℕ) : ℚ) * ((R / d : ℕ) : ℚ)) ≤
            (R : ℚ) * (R : ℚ) *
              (Finset.Icc 4 R).sum (fun d => 1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hterm
        have htel : ∀ n ≥ 3, (Finset.Icc 4 n).sum (fun d => (1 / ((d : ℚ) - 1) - 1 / (d : ℚ))) =
            1 / 3 - 1 / (n : ℚ) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hI : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
            push_cast
            ring
        have htelR := htel R (by omega)
        have hle_third : (Finset.Icc 4 R).sum (fun d => (1 / ((d : ℚ) - 1) - 1 / (d : ℚ))) ≤
            1 / 3 := by
          rw [htelR]
          have : (0 : ℚ) ≤ 1 / (R : ℚ) := by positivity
          linarith
        have hmul : (R : ℚ) * (R : ℚ) *
            (Finset.Icc 4 R).sum (fun d => (1 / ((d : ℚ) - 1) - 1 / (d : ℚ))) ≤
            (R : ℚ) * (R : ℚ) * (1 / 3) :=
          mul_le_mul_of_nonneg_left hle_third (by positivity)
        linarith
      exact_mod_cast hq
    omega

lemma check_lower_small :
    checkPhiRange 124 (fun r phiR => decide (r * r + 2 * r ≤ 4 * phiR)) 124 0 = true := by
  decide

/-- **Elementary Totient Sum Lower Bound**: `4 * Φ(R) ≥ R^2 + 2R` for all `R ≥ 1`. -/
theorem four_mul_Phi_ge (R : ℕ) (hR : 1 ≤ R) : R * R + 2 * R ≤ 4 * Phi R := by
  by_cases h124 : R ≤ 124
  · have h := checkPhiRange_sound 124 (fun r phiR => decide (r * r + 2 * r ≤ 4 * phiR))
      124 0 (by simp [Phi]) (by omega) check_lower_small R (by omega) h124
    exact of_decide_eq_true h
  · have hdir := dirichlet_Phi_identity R
    have hsplit : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [mem_Icc]; omega), Nat.div_one] at hdir
    have hsum_upper : 32 * (Finset.Icc 2 R).sum (fun d => Phi (R / d)) ≤
        11 * (Finset.Icc 2 R).sum (fun d => (R / d) * (R / d)) + 45 * R := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc (Finset.Icc 2 R).sum (fun d => 32 * Phi (R / d))
          ≤ (Finset.Icc 2 R).sum (fun d => 11 * (R / d) * (R / d) + 45) :=
            Finset.sum_le_sum (fun d _ => thirtytwo_mul_Phi_le (R / d))
        _ = (Finset.Icc 2 R).sum (fun d => 11 * ((R / d) * (R / d))) +
            (Finset.Icc 2 R).sum (fun _ => 45) := by
              rw [Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl (fun d _ => by ring)
        _ ≤ (Finset.Icc 2 R).sum (fun d => 11 * ((R / d) * (R / d))) + 45 * R := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              have : (R + 1 - 2) * 45 ≤ 45 * R := by omega
              omega
    have htel := thirty_six_sum_div_sq_le R
    nlinarith

/-! ## Section 2: Staircase Defect-One Inequality -/

/-- A pair `(a, b)` of nonzero distinct integers is bad relative to `0` if `{0, a, b}` is not a 3-AP. -/
def IsBadPairZ (a b : ℤ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a + b ≠ 0 ∧ b ≠ 2 * a ∧ a ≠ 2 * b

instance (a b : ℤ) : Decidable (IsBadPairZ a b) := by
  unfold IsBadPairZ
  infer_instance

/-- The set of primitive bad pairs `(a, b)` with `a < b` covered by at least one `(l, r) ∈ S`. -/
def primBad (S : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  let L := S.sup Prod.fst
  let R := S.sup Prod.snd
  ((Finset.Icc (-(L : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(L : ℤ)) (R : ℤ))).filter (fun p =>
    p.1 < p.2 ∧ IsBadPairZ p.1 p.2 ∧ Nat.gcd p.1.natAbs p.2.natAbs = 1 ∧
    ∃ q ∈ S, -(q.1 : ℤ) ≤ p.1 ∧ p.2 ≤ (q.2 : ℤ))

lemma mem_primBad_iff (S : Finset (ℕ × ℕ)) (a b : ℤ) :
    (a, b) ∈ primBad S ↔
      a < b ∧ IsBadPairZ a b ∧ Nat.gcd a.natAbs b.natAbs = 1 ∧
      ∃ q ∈ S, -(q.1 : ℤ) ≤ a ∧ b ≤ (q.2 : ℤ) := by
  unfold primBad
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hab, hbad, hgcd, q, hqS, hqa, hqb⟩
    have hqL : q.1 ≤ S.sup Prod.fst := Finset.le_sup (f := Prod.fst) hqS
    have hqR : q.2 ≤ S.sup Prod.snd := Finset.le_sup (f := Prod.snd) hqS
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hab, hbad, hgcd, q, hqS, hqa, hqb⟩

/-- Case A of the Staircase Defect-One Inequality: no `(l, r) ∈ S` has both `l ≥ 2` and `r ≥ 2`. -/
lemma staircase_defect_zero (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 3 ≤ p.1 + p.2)
    (hno22 : ¬ ∃ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2) :
    S.card ≤ (primBad S).card := by
  let f : ℕ × ℕ → ℤ × ℤ := fun p =>
    if p.1 = 0 then (1, (p.2 : ℤ))
    else if p.1 = 1 then (-1, (p.2 : ℤ))
    else if p.2 = 0 then (-(p.1 : ℤ), -1)
    else (-(p.1 : ℤ), 1)
  have hmaps : Set.MapsTo f (S : Set (ℕ × ℕ)) ((primBad S) : Set (ℤ × ℤ)) := by
    intro p hp
    simp only [mem_coe, mem_primBad_iff] at hp ⊢
    have hp3 := hS p hp
    have hnot : ¬ (2 ≤ p.1 ∧ 2 ≤ p.2) := fun h => hno22 ⟨p, hp, h⟩
    dsimp [f]
    split_ifs
    · refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by simp, p, hp, by omega, by omega⟩
    · refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by simp, p, hp, by omega, by omega⟩
    · refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by simp, p, hp, by omega, by omega⟩
    · refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by simp, p, hp, by omega, by omega⟩
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    simp only [mem_coe] at hp hq
    have hp3 := hS p hp
    have hq3 := hS q hq
    have hpnot : ¬ (2 ≤ p.1 ∧ 2 ≤ p.2) := fun h => hno22 ⟨p, hp, h⟩
    have hqnot : ¬ (2 ≤ q.1 ∧ 2 ≤ q.2) := fun h => hno22 ⟨q, hq, h⟩
    dsimp [f] at heq
    split_ifs at heq <;> rcases Prod.mk.inj heq with ⟨e1, e2⟩ <;> ext <;> omega
  exact Finset.card_le_card_of_injOn f hmaps hinj

/-- Helper: count of non-coprime pairs `(l, r)` with `1 ≤ l < r ≤ R`. -/
lemma card_lt_noncoprime_le (R : ℕ) :
    (((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card ≤
    (Finset.Icc 3 R).sum (fun r => r - 1 - myPhi r) := by
  let A := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)
  have hbi : A = (Finset.Icc 3 R).biUnion (fun r =>
      ((Finset.Icc 1 (r - 1)).filter (fun l => Nat.gcd l r ≠ 1)).image (fun l => (l, r))) := by
    ext ⟨l, r⟩
    simp only [A, mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨⟨hl1, _⟩, ⟨_, hrR⟩⟩, hlr, hnc⟩
      have hr3 : 3 ≤ r := by
        by_contra h
        have hr2 : r = 2 := by omega
        have hl1' : l = 1 := by omega
        subst hr2; subst hl1'
        exact hnc rfl
      exact ⟨r, ⟨hr3, hrR⟩, l, ⟨⟨hl1, by omega⟩, hnc⟩, rfl⟩
    · rintro ⟨r', ⟨hr3, hrR⟩, l', ⟨⟨hl1, hlr⟩, hnc⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨⟨⟨hl1, by omega⟩, ⟨by omega, hrR⟩⟩, by omega, hnc⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_le_sum (fun r hr => ?_)
    simp only [mem_Icc] at hr
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have htot : ((Finset.Icc 1 (r - 1)).filter (fun l => Nat.gcd l r = 1)).card = myPhi r := by
      unfold myPhi
      congr 1
      ext l
      simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨_, hlr⟩, hg⟩; exact ⟨by omega, hg⟩
      · rintro ⟨hlr, hg⟩
        refine ⟨⟨?_, by omega⟩, hg⟩
        by_contra h0
        have hl0 : l = 0 := by omega
        subst hl0
        rw [Nat.gcd_zero_left] at hg
        omega
    have hsum := Finset.filter_card_add_filter_neg_card_eq_card
      (s := Finset.Icc 1 (r - 1)) (p := fun l => Nat.gcd l r = 1)
    rw [htot, Nat.card_Icc] at hsum
    omega
  · intro r1 _ r2 _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

/-- Helper: algebraic inequality combining `sum_{r=3}^R (r - 1 - φ(r))` and `four_mul_Phi_ge`. -/
lemma sum_Icc_three_ineq (R : ℕ) (hR : 2 ≤ R) :
    2 * (R - 2) + 2 * (Finset.Icc 3 R).sum (fun r => r - 1 - myPhi r) + (R - 2) ≤
    2 * (Finset.Icc 3 R).sum myPhi := by
  by_cases hR2 : R = 2
  · subst hR2; simp
  · have hR3 : 3 ≤ R := by omega
    have hsplit_Phi : Phi R = 2 + (Finset.Icc 3 R).sum myPhi := by
      unfold Phi
      have hI : Finset.Icc 1 R = insert 1 (insert 2 (Finset.Icc 3 R)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp only [mem_insert, mem_Icc]; omega),
          Finset.sum_insert (by simp only [mem_Icc]; omega), myPhi_one, myPhi_two]
      omega
    have hsum_sub : (Finset.Icc 3 R).sum (fun r => r - 1 - myPhi r) + (Finset.Icc 3 R).sum myPhi =
        (Finset.Icc 3 R).sum (fun r => r - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      simp only [mem_Icc] at hr
      have := myPhi_le_pred r (by omega)
      omega
    have hsum_r1 : 2 * (Finset.Icc 3 R).sum (fun r => r - 1) = R * (R - 1) - 2 := by
      clear hsplit_Phi hsum_sub
      induction R, hR3 using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hI : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega)]
        have hm2 : m * (m - 1) ≥ 2 := by nlinarith
        have hm2' : (m + 1) * m ≥ 2 := by nlinarith
        have hm1 : 1 ≤ m := by omega
        zify [hm2, hm2', hm1] at ih ⊢
        nlinarith
    have hPhi_ge := four_mul_Phi_ge R (by omega)
    have hRge : R * (R - 1) ≥ 2 := by nlinarith
    have hRmul : R * (R - 1) + R = R * R := by
      cases R with
      | zero => omega
      | succ k => simp [Nat.mul_succ]; ring
    omega

/-- **Staircase Defect-One Inequality**:
For any finite `S ⊆ {(l, r) ∈ ℕ² : l + r ≥ 3}`,
`S.card ≤ (primBad S).card + (if ∃ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2 then 1 else 0)`. -/
theorem staircase_defect_one (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, 3 ≤ p.1 + p.2) :
    S.card ≤ (primBad S).card + if ∃ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2 then 1 else 0 := by
  by_cases h22 : ∃ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2
  · rw [if_pos h22]
    set L := S.sup Prod.fst
    set R := S.sup Prod.snd
    rcases h22 with ⟨p22, hp22S, hp22L, hp22R⟩
    have hL2 : 2 ≤ L := le_trans hp22L (Finset.le_sup (f := Prod.fst) hp22S)
    have hR2 : 2 ≤ R := le_trans hp22R (Finset.le_sup (f := Prod.snd) hp22S)
    let S_cop := S.filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.gcd p.1 p.2 = 1)
    let B_mix := S_cop.image (fun p => (-(p.1 : ℤ), (p.2 : ℤ)))
    let B_right := (Finset.Icc 3 R).biUnion (fun r =>
      ((Finset.range r).filter (fun a => Nat.gcd a r = 1)).image (fun a => ((a : ℤ), (r : ℤ))))
    let B_left := (Finset.Icc 3 L).biUnion (fun l =>
      ((Finset.range l).filter (fun a => Nat.gcd a l = 1)).image (fun a => (-(l : ℤ), -(a : ℤ))))
    have hmix_sub : B_mix ⊆ primBad S := by
      intro x hx
      simp only [B_mix, S_cop, mem_image, mem_filter] at hx
      rcases hx with ⟨p, ⟨hpS, hp1, hp2, hgcd⟩, rfl⟩
      rw [mem_primBad_iff]
      have hp3 := hS p hpS
      have hne : p.1 ≠ p.2 := by
        intro heq
        rw [heq, Nat.gcd_self] at hgcd
        omega
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by simpa using hgcd, p, hpS, by omega, by omega⟩
    have hright_sub : B_right ⊆ primBad S := by
      intro x hx
      simp only [B_right, mem_biUnion, mem_Icc, mem_image, mem_filter, mem_range] at hx
      rcases hx with ⟨r, ⟨hr3, hrR⟩, a, ⟨har, hgcd⟩, rfl⟩
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [Nat.gcd_zero_left] at hgcd
        omega
      have h2a : r ≠ 2 * a := by
        intro heq
        have ha_dvd : a ∣ r := ⟨2, by omega⟩
        have hg : Nat.gcd a r = a := Nat.gcd_eq_left ha_dvd
        rw [hg] at hgcd
        omega
      have hSne : S.Nonempty := ⟨p22, hp22S⟩
      obtain ⟨q, hqS, hqR⟩ := Finset.exists_mem_eq_sup S hSne Prod.snd
      rw [mem_primBad_iff]
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by simpa using hgcd, q, hqS, by omega, by omega⟩
    have hleft_sub : B_left ⊆ primBad S := by
      intro x hx
      simp only [B_left, mem_biUnion, mem_Icc, mem_image, mem_filter, mem_range] at hx
      rcases hx with ⟨l, ⟨hl3, hlL⟩, a, ⟨hal, hgcd⟩, rfl⟩
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [Nat.gcd_zero_left] at hgcd
        omega
      have h2a : l ≠ 2 * a := by
        intro heq
        have ha_dvd : a ∣ l := ⟨2, by omega⟩
        have hg : Nat.gcd a l = a := Nat.gcd_eq_left ha_dvd
        rw [hg] at hgcd
        omega
      have hSne : S.Nonempty := ⟨p22, hp22S⟩
      obtain ⟨q, hqS, hqL⟩ := Finset.exists_mem_eq_sup S hSne Prod.fst
      rw [mem_primBad_iff]
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by simpa [Nat.gcd_comm] using hgcd, q, hqS, by omega, by omega⟩
    have hdisj_mr : Disjoint B_mix B_right := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [B_mix, S_cop, mem_image, mem_filter] at h1
      simp only [B_right, mem_biUnion, mem_image, mem_filter, mem_range] at h2
      rcases h1 with ⟨p, ⟨_, hp1, _, _⟩, rfl⟩
      rcases h2 with ⟨_, _, a, _, heq⟩
      have := (Prod.mk.inj heq).1
      omega
    have hdisj_ml : Disjoint B_mix B_left := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [B_mix, S_cop, mem_image, mem_filter] at h1
      simp only [B_left, mem_biUnion, mem_image, mem_filter, mem_range, mem_Icc] at h2
      rcases h1 with ⟨p, ⟨_, _, hp2, _⟩, rfl⟩
      rcases h2 with ⟨_, _, a, _, heq⟩
      have := (Prod.mk.inj heq).2
      omega
    have hdisj_rl : Disjoint B_right B_left := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [B_right, mem_biUnion, mem_image, mem_filter, mem_range, mem_Icc] at h1
      simp only [B_left, mem_biUnion, mem_image, mem_filter, mem_range, mem_Icc] at h2
      rcases h1 with ⟨r, ⟨hr3, _⟩, _, _, rfl⟩
      rcases h2 with ⟨_, _, b, _, heq⟩
      have := (Prod.mk.inj heq).2
      omega
    have hcard_mix : B_mix.card = S_cop.card := by
      refine Finset.card_image_of_injective _ (fun _ _ h => ?_)
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      ext <;> omega
    have hcard_right : B_right.card = (Finset.Icc 3 R).sum myPhi := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.card_image_of_injective _ (fun _ _ h => by have := (Prod.mk.inj h).1; omega)]
        rfl
      · intro r1 _ r2 _ hne
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        have := (Prod.mk.inj heq).2
        omega
    have hcard_left : B_left.card = (Finset.Icc 3 L).sum myPhi := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.card_image_of_injective _ (fun _ _ h => by have := (Prod.mk.inj h).2; omega)]
        rfl
      · intro l1 _ l2 _ hne
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        have := (Prod.mk.inj heq).1
        omega
    have hprim_ge : S_cop.card + (Finset.Icc 3 R).sum myPhi + (Finset.Icc 3 L).sum myPhi ≤
        (primBad S).card := by
      have hunion : (B_mix ∪ B_right) ∪ B_left ⊆ primBad S :=
        Finset.union_subset (Finset.union_subset hmix_sub hright_sub) hleft_sub
      have hdisj_mrl : Disjoint (B_mix ∪ B_right) B_left :=
        Finset.disjoint_union_left.mpr ⟨hdisj_ml, hdisj_rl⟩
      calc S_cop.card + (Finset.Icc 3 R).sum myPhi + (Finset.Icc 3 L).sum myPhi
          = B_mix.card + B_right.card + B_left.card := by rw [hcard_mix, hcard_right, hcard_left]
        _ = (B_mix ∪ B_right).card + B_left.card := by rw [Finset.card_union_of_disjoint hdisj_mr]
        _ = ((B_mix ∪ B_right) ∪ B_left).card := (Finset.card_union_of_disjoint hdisj_mrl).symm
        _ ≤ (primBad S).card := Finset.card_le_card hunion
    let S_l0 := (Finset.Icc 3 R).image (fun r => (0, r))
    let S_r0 := (Finset.Icc 3 L).image (fun l => (l, 0))
    let S_lt := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)
    let S_gt := ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).filter (fun p => p.2 < p.1 ∧ Nat.gcd p.1 p.2 ≠ 1)
    let S_diag := (Finset.Icc 3 (min L R)).image (fun k => (k, k))
    have hcover : S ⊆ S_cop ∪ (S_l0 ∪ (S_r0 ∪ (S_lt ∪ (S_gt ∪ (S_diag ∪ {(2, 2)}))))) := by
      intro p hp
      have hp3 := hS p hp
      have hpL : p.1 ≤ L := Finset.le_sup (f := Prod.fst) hp
      have hpR : p.2 ≤ R := Finset.le_sup (f := Prod.snd) hp
      simp only [mem_union, mem_singleton, S_cop, S_l0, S_r0, S_lt, S_gt, S_diag,
        mem_filter, mem_image, mem_product, mem_Icc]
      by_cases h1 : p.1 = 0
      · right; left; exact ⟨p.2, ⟨by omega, hpR⟩, by ext <;> omega⟩
      · by_cases h2 : p.2 = 0
        · right; right; left; exact ⟨p.1, ⟨by omega, hpL⟩, by ext <;> omega⟩
        · by_cases hg : Nat.gcd p.1 p.2 = 1
          · left; exact ⟨hp, by omega, by omega, hg⟩
          · by_cases hlt : p.1 < p.2
            · right; right; right; left
              exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, hpR⟩⟩, hlt, hg⟩
            · by_cases hgt : p.2 < p.1
              · right; right; right; right; left
                exact ⟨⟨⟨by omega, hpL⟩, ⟨by omega, by omega⟩⟩, hgt, hg⟩
              · by_cases h2p : p.1 = 2
                · right; right; right; right; right; right
                  ext <;> omega
                · right; right; right; right; right; left
                  exact ⟨p.1, ⟨by omega, by omega⟩, by ext <;> omega⟩
    have hcard_l0 : S_l0.card = R - 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc]; omega
    have hcard_r0 : S_r0.card = L - 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Icc]; omega
    have hcard_lt : S_lt.card ≤ (Finset.Icc 3 R).sum (fun r => r - 1 - myPhi r) :=
      card_lt_noncoprime_le R
    have hcard_gt : S_gt.card ≤ (Finset.Icc 3 L).sum (fun l => l - 1 - myPhi l) := by
      have hswap : S_gt.card = (((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).filter
          (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [S_gt, mem_filter, mem_product, mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rwa [Nat.gcd_comm]⟩
        · intro _ _ _ _ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          ext <;> assumption
        · intro q hq
          simp only [mem_filter, mem_product, mem_Icc] at hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [S_gt, mem_filter, mem_product, mem_Icc]
          exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, by rwa [Nat.gcd_comm]⟩
      rw [hswap]
      exact card_lt_noncoprime_le L
    have hcard_diag : 2 * S_diag.card ≤ (L - 2) + (R - 2) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Icc]
      omega
    have hS_le : S.card ≤ S_cop.card + S_l0.card + S_r0.card + S_lt.card + S_gt.card + S_diag.card + 1 := by
      calc S.card ≤ (S_cop ∪ (S_l0 ∪ (S_r0 ∪ (S_lt ∪ (S_gt ∪ (S_diag ∪ {(2, 2)})))))).card :=
            Finset.card_le_card hcover
        _ ≤ S_cop.card + (S_l0 ∪ (S_r0 ∪ (S_lt ∪ (S_gt ∪ (S_diag ∪ {(2, 2)}))))).card :=
            Finset.card_union_le _ _
        _ ≤ S_cop.card + (S_l0.card + (S_r0 ∪ (S_lt ∪ (S_gt ∪ (S_diag ∪ {(2, 2)})))).card) := by
            have := Finset.card_union_le S_l0 (S_r0 ∪ (S_lt ∪ (S_gt ∪ (S_diag ∪ {(2, 2)})))); omega
        _ ≤ S_cop.card + S_l0.card + S_r0.card + (S_lt ∪ (S_gt ∪ (S_diag ∪ {(2, 2)}))).card := by
            have := Finset.card_union_le S_r0 (S_lt ∪ (S_gt ∪ (S_diag ∪ {(2, 2)}))); omega
        _ ≤ S_cop.card + S_l0.card + S_r0.card + S_lt.card + (S_gt ∪ (S_diag ∪ {(2, 2)})).card := by
            have := Finset.card_union_le S_lt (S_gt ∪ (S_diag ∪ {(2, 2)})); omega
        _ ≤ S_cop.card + S_l0.card + S_r0.card + S_lt.card + S_gt.card + (S_diag ∪ {(2, 2)}).card := by
            have := Finset.card_union_le S_gt (S_diag ∪ {(2, 2)}); omega
        _ ≤ S_cop.card + S_l0.card + S_r0.card + S_lt.card + S_gt.card + S_diag.card + 1 := by
            have := Finset.card_union_le S_diag {(2, 2)}; simp at this; omega
    have hR_ineq := sum_Icc_three_ineq R hR2
    have hL_ineq := sum_Icc_three_ineq L hL2
    omega
  · rw [if_neg h22, add_zero]
    exact staircase_defect_zero S hS h22

/-! ## Section 3: Private Bad Pair Theorem (`Q`-Closure Forces AP) -/

/-- An integer finite set is a nonempty arithmetic progression. -/
def IsZAP (Z : Finset ℤ) : Prop :=
  ∃ a : ℤ, ∃ d k : ℕ, 0 < d ∧ 0 < k ∧
    Z = (Finset.range k).image (fun i : ℕ => a + (i : ℤ) * (d : ℤ))

/-- Helper: gcd of a list of natural numbers. -/
def listGcd : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.gcd a (listGcd l)

lemma listGcd_dvd : ∀ (l : List ℕ) (x : ℕ), x ∈ l → listGcd l ∣ x
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hx
    · exact Nat.gcd_dvd_left a (listGcd l)
    · exact dvd_trans (Nat.gcd_dvd_right a (listGcd l)) (listGcd_dvd l x hx)

lemma dvd_listGcd : ∀ (l : List ℕ) (g : ℕ), (∀ x ∈ l, g ∣ x) → g ∣ listGcd l
  | [], _, _ => dvd_zero _
  | a :: l, g, h =>
    Nat.dvd_gcd (h a (by simp)) (dvd_listGcd l g (fun x hx => h x (by simp [hx])))

/-- **Q-Closure Forces AP (Coprime Version)**:
If `0 ∈ Z`, `1 ∈ Z`, and `Z` is Q-closed, then `Z` is a contiguous interval. -/
lemma q_closure_interval (Z : Finset ℤ) (h0 : (0 : ℤ) ∈ Z) (h1 : (1 : ℤ) ∈ Z)
    (hQ : ∀ x ∈ Z, ∀ y ∈ Z, IsBadPairZ x y →
      ∀ m : ℤ, min 0 (min x y) ≤ m → m ≤ max 0 (max x y) →
        ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℤ) ∣ m → m ∈ Z) :
    IsZAP Z := by
  have hne : Z.Nonempty := ⟨0, h0⟩
  let lo := Z.min' hne
  let hi := Z.max' hne
  have hlo_mem : lo ∈ Z := Finset.min'_mem Z hne
  have hhi_mem : hi ∈ Z := Finset.max'_mem Z hne
  have hlo_le0 : lo ≤ 0 := Finset.min'_le Z 0 h0
  have h1_lehi : 1 ≤ hi := Finset.le_max' Z 1 h1
  have hmem_Icc : ∀ m : ℤ, lo ≤ m → m ≤ hi → m ∈ Z := by
    intro m hm1 hm2
    by_cases hm_pos : 0 ≤ m
    · by_cases hhi3 : 3 ≤ hi
      · have hbad : IsBadPairZ 1 hi := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        have hgcd : Nat.gcd (1 : ℤ).natAbs hi.natAbs = 1 := by simp
        exact hQ 1 h1 hi hhi_mem hbad m (by omega) (by omega) (by rw [hgcd]; simp)
      · have : m = 0 ∨ m = 1 ∨ m = hi := by omega
        rcases this with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact hhi_mem
    · by_cases hlo2 : lo ≤ -2
      · have hbad : IsBadPairZ 1 lo := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        have hgcd : Nat.gcd (1 : ℤ).natAbs lo.natAbs = 1 := by simp
        exact hQ 1 h1 lo hlo_mem hbad m (by omega) (by omega) (by rw [hgcd]; simp)
      · have : m = lo := by omega
        subst this
        exact hlo_mem
  refine ⟨lo, 1, (hi - lo).toNat + 1, by omega, by omega, ?_⟩
  ext m
  simp only [mem_image, mem_range]
  constructor
  · intro hm
    have h1' : lo ≤ m := Finset.min'_le Z m hm
    have h2' : m ≤ hi := Finset.le_max' Z m hm
    refine ⟨(m - lo).toNat, by omega, by omega⟩
  · rintro ⟨i, hi_lt, rfl⟩
    exact hmem_Icc (lo + (i : ℤ) * 1) (by omega) (by omega)

/-- **Q-Closure Forces AP (General Version)**:
If `0 ∈ Z` and `Z` is closed under minimal APs `Q(x, y)` for all bad pairs `x, y ∈ Z`,
then `Z` is a nonempty arithmetic progression. -/
theorem q_closure_implies_ap (Z : Finset ℤ) (h0 : (0 : ℤ) ∈ Z)
    (hQ : ∀ x ∈ Z, ∀ y ∈ Z, IsBadPairZ x y →
      ∀ m : ℤ, min 0 (min x y) ≤ m → m ≤ max 0 (max x y) →
        ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℤ) ∣ m → m ∈ Z) :
    IsZAP Z := by
  by_cases htriv : Z.erase 0 = ∅
  · have hZ0 : Z = {0} := by
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have : x ∈ Z.erase 0 := Finset.mem_erase.mpr ⟨hne, hx⟩
        rw [htriv] at this
        simp at this
      · rintro rfl; exact h0
    refine ⟨0, 1, 1, by omega, by omega, ?_⟩
    rw [hZ0]; decide
  · have hnz : (Z.erase 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr htriv
    let L := (Z.erase 0).toList.map Int.natAbs
    let G := listGcd L
    have hG_dvd : ∀ x ∈ Z, (G : ℤ) ∣ x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact dvd_zero _
      · have hmem : x.natAbs ∈ L :=
          List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hx0, hx⟩), rfl⟩
        exact Int.natCast_dvd.mpr (listGcd_dvd L x.natAbs hmem)
    have hG_pos : 0 < G := by
      rcases hnz with ⟨x, hx⟩
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hmem : x.natAbs ∈ L := List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩
      have hd := listGcd_dvd L x.natAbs hmem
      have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
      by_contra h0G
      have hG0 : G = 0 := by omega
      rw [hG0, zero_dvd_iff] at hd
      omega
    let Z' := Z.image (fun x => x / (G : ℤ))
    have h0' : (0 : ℤ) ∈ Z' := Finset.mem_image.mpr ⟨0, h0, by simp⟩
    have hmul : ∀ x ∈ Z, (G : ℤ) * (x / (G : ℤ)) = x := fun x hx =>
      Int.mul_ediv_cancel' (hG_dvd x hx)
    have hQ' : ∀ x' ∈ Z', ∀ y' ∈ Z', IsBadPairZ x' y' →
        ∀ m : ℤ, min 0 (min x' y') ≤ m → m ≤ max 0 (max x' y') →
          ((Nat.gcd x'.natAbs y'.natAbs : ℕ) : ℤ) ∣ m → m ∈ Z' := by
      intro x' hx' y' hy' hbad m hm1 hm2 hdvd
      rcases Finset.mem_image.mp hx' with ⟨x, hxZ, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hyZ, rfl⟩
      have hxG := hmul x hxZ
      have hyG := hmul y hyZ
      have hbadxy : IsBadPairZ x y := by
        rcases hbad with ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hc
        · apply h1; rw [hc]; simp
        · apply h2; rw [hc]; simp
        · apply h3; rw [hc]
        · apply h4; nlinarith
        · apply h5; nlinarith
        · apply h6; nlinarith
      have hgcd_scale : Nat.gcd x.natAbs y.natAbs =
          G * Nat.gcd (x / (G : ℤ)).natAbs (y / (G : ℤ)).natAbs := by
        have hxa : x.natAbs = G * (x / (G : ℤ)).natAbs := by
          conv_lhs => rw [← hxG]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hya : y.natAbs = G * (y / (G : ℤ)).natAbs := by
          conv_lhs => rw [← hyG]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [hxa, hya, Nat.gcd_mul_left]
      have hGm_mem : (G : ℤ) * m ∈ Z := by
        have hGposZ : (0 : ℤ) < (G : ℤ) := by exact_mod_cast hG_pos
        apply hQ x hxZ y hyZ hbadxy ((G : ℤ) * m)
        · simp only [min_le_iff] at hm1 ⊢
          rcases hm1 with h | h | h
          · left; nlinarith
          · right; left; nlinarith
          · right; right; nlinarith
        · simp only [le_max_iff] at hm2 ⊢
          rcases hm2 with h | h | h
          · left; nlinarith
          · right; left; nlinarith
          · right; right; nlinarith
        · rw [hgcd_scale]
          push_cast
          exact mul_dvd_mul_left (G : ℤ) hdvd
      refine Finset.mem_image.mpr ⟨(G : ℤ) * m, hGm_mem, ?_⟩
      exact Int.mul_ediv_cancel_left m (by exact_mod_cast (show G ≠ 0 by omega))
    have hnz' : (Z'.erase 0).Nonempty := by
      rcases hnz with ⟨x, hx⟩
      have hxZ := (Finset.mem_erase.mp hx).2
      have hx0 := (Finset.mem_erase.mp hx).1
      refine ⟨x / (G : ℤ), Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨x, hxZ, rfl⟩⟩⟩
      intro h0'
      have := hmul x hxZ
      rw [h0', mul_zero] at this
      exact hx0 this.symm
    obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image (Z'.erase 0) Int.natAbs hnz'
    have haZ' : a ∈ Z' := (Finset.mem_erase.mp ha_mem).2
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha_mem).1
    have ha_abs_eq1 : a.natAbs = 1 := by
      by_contra hne1
      have ha_ge2 : 2 ≤ a.natAbs := by
        have := Int.natAbs_pos.mpr ha0
        omega
      have hex_b : ∃ b ∈ Z'.erase 0, ¬ (a.natAbs ∣ b.natAbs) := by
        by_contra hall
        push_neg at hall
        have hGa_dvd : G * a.natAbs ∣ G := by
          apply dvd_listGcd
          intro v hv
          rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
          have hx' := Finset.mem_toList.mp hx
          have hxZ := (Finset.mem_erase.mp hx').2
          have hx0 := (Finset.mem_erase.mp hx').1
          have hxG := hmul x hxZ
          have hq_mem : x / (G : ℤ) ∈ Z'.erase 0 := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨x, hxZ, rfl⟩⟩
            intro h0'; rw [h0', mul_zero] at hxG; exact hx0 hxG.symm
          have hdvd_q := hall (x / (G : ℤ)) hq_mem
          have hxa : x.natAbs = G * (x / (G : ℤ)).natAbs := by
            conv_lhs => rw [← hxG]
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [hxa]
          exact Nat.mul_dvd_mul_left G hdvd_q
        have hle : G * a.natAbs ≤ G := Nat.le_of_dvd hG_pos hGa_dvd
        nlinarith
      rcases hex_b with ⟨b, hb_mem, hndvd⟩
      have hbZ' : b ∈ Z' := (Finset.mem_erase.mp hb_mem).2
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb_mem).1
      have hbad : IsBadPairZ a b := by
        refine ⟨ha0, hb0, ?_, ?_, ?_, ?_⟩
        · intro heq; subst heq; exact hndvd (dvd_refl _)
        · intro hsum
          have : b = -a := by omega
          subst this
          exact hndvd (by simp)
        · intro h2a
          subst h2a
          exact hndvd (by rw [Int.natAbs_mul]; exact ⟨2, by ring⟩)
        · intro h2b
          have hle := ha_min b hb_mem
          rw [h2b, Int.natAbs_mul] at hle
          have hbpos : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
          have : (2 : ℤ).natAbs = 2 := rfl
          rw [this] at hle
          omega
      let g := Nat.gcd a.natAbs b.natAbs
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b.natAbs (Int.natAbs_pos.mpr ha0)
      have hg_lt : g < a.natAbs := by
        have hle := Nat.gcd_le_left b.natAbs (Int.natAbs_pos.mpr ha0)
        have hne : g ≠ a.natAbs := by
          intro heq
          exact hndvd (heq ▸ Nat.gcd_dvd_right a.natAbs b.natAbs)
        omega
      by_cases hapos : 0 < a
      · have hg_mem : (g : ℤ) ∈ Z' := by
          apply hQ' a haZ' b hbZ' hbad (g : ℤ)
          · exact le_trans (min_le_left 0 (min a b)) (by omega)
          · have : (g : ℤ) ≤ a := by omega
            exact le_trans this (le_trans (le_max_left a b) (le_max_right 0 (max a b)))
          · exact dvd_refl _
        have hmin := ha_min (g : ℤ) (Finset.mem_erase.mpr ⟨by omega, hg_mem⟩)
        simp only [Int.natAbs_natCast] at hmin
        omega
      · have hng_mem : -(g : ℤ) ∈ Z' := by
          apply hQ' a haZ' b hbZ' hbad (-(g : ℤ))
          · have : a ≤ -(g : ℤ) := by omega
            exact le_trans (min_le_right 0 (min a b)) (le_trans (min_le_left a b) this)
          · exact le_trans (by omega) (le_max_left 0 (max a b))
          · exact dvd_neg.mpr (dvd_refl _)
        have hmin := ha_min (-(g : ℤ)) (Finset.mem_erase.mpr ⟨by omega, hng_mem⟩)
        simp only [Int.natAbs_neg, Int.natAbs_natCast] at hmin
        omega
    have hZ'_ap : IsZAP Z' := by
      have ha1 : a = 1 ∨ a = -1 := by omega
      rcases ha1 with rfl | rfl
      · exact q_closure_interval Z' h0' haZ' hQ'
      · let Zn := Z'.image (fun x => -x)
        have h0n : (0 : ℤ) ∈ Zn := Finset.mem_image.mpr ⟨0, h0', by simp⟩
        have h1n : (1 : ℤ) ∈ Zn := Finset.mem_image.mpr ⟨-1, haZ', by simp⟩
        have hQn : ∀ x ∈ Zn, ∀ y ∈ Zn, IsBadPairZ x y →
            ∀ m : ℤ, min 0 (min x y) ≤ m → m ≤ max 0 (max x y) →
              ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℤ) ∣ m → m ∈ Zn := by
          intro x hx y hy hbad m hm1 hm2 hdvd
          rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
          have hbad0 : IsBadPairZ x0 y0 := by
            rcases hbad with ⟨c1, c2, c3, c4, c5, c6⟩
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hnm : -m ∈ Z' := by
            apply hQ' x0 hx0 y0 hy0 hbad0 (-m)
            · simp only [le_max_iff] at hm2
              simp only [min_le_iff]
              rcases hm2 with h | h | h
              · left; omega
              · right; left; omega
              · right; right; omega
            · simp only [min_le_iff] at hm1
              simp only [le_max_iff]
              rcases hm1 with h | h | h
              · left; omega
              · right; left; omega
              · right; right; omega
            · simp only [Int.natAbs_neg] at hdvd
              exact dvd_neg.mpr hdvd
          exact Finset.mem_image.mpr ⟨-m, hnm, by simp⟩
        rcases q_closure_interval Zn h0n h1n hQn with ⟨a0, d0, k0, hd0, hk0, hZn⟩
        refine ⟨-(a0 + ((k0 - 1 : ℕ) : ℤ) * (d0 : ℤ)), d0, k0, hd0, hk0, ?_⟩
        ext x
        have hx_iff : x ∈ Z' ↔ -x ∈ Zn := by
          simp only [Zn, mem_image]
          constructor
          · intro h; exact ⟨x, h, rfl⟩
          · rintro ⟨y, hy, h⟩; have : y = x := by omega; rwa [← this]
        rw [hx_iff, hZn]
        simp only [mem_image, mem_range]
        constructor
        · rintro ⟨i, hi, heq⟩
          refine ⟨k0 - 1 - i, by omega, ?_⟩
          have : ((k0 - 1 - i : ℕ) : ℤ) = ((k0 - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
          rw [this]; linarith
        · rintro ⟨j, hj, heq⟩
          refine ⟨k0 - 1 - j, by omega, ?_⟩
          have : ((k0 - 1 - j : ℕ) : ℤ) = ((k0 - 1 : ℕ) : ℤ) - (j : ℤ) := by omega
          rw [this]; linarith
    rcases hZ'_ap with ⟨a0, d0, k0, hd0, hk0, hZ'eq⟩
    refine ⟨(G : ℤ) * a0, G * d0, k0, Nat.mul_pos hG_pos hd0, hk0, ?_⟩
    ext x
    simp only [mem_image, mem_range]
    constructor
    · intro hx
      have hx' : x / (G : ℤ) ∈ Z' := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [hZ'eq] at hx'
      rcases Finset.mem_image.mp hx' with ⟨i, hi, heq⟩
      refine ⟨i, Finset.mem_range.mp hi, ?_⟩
      have hmx := hmul x hx
      rw [← heq] at hmx
      push_cast
      linarith
    · rintro ⟨i, hi, rfl⟩
      have hmem' : a0 + (i : ℤ) * (d0 : ℤ) ∈ Z' := by
        rw [hZ'eq]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      rcases Finset.mem_image.mp hmem' with ⟨y, hyZ, hy⟩
      have hmy := hmul y hyZ
      rw [hy] at hmy
      have heq : (G : ℤ) * a0 + (i : ℤ) * ((G * d0 : ℕ) : ℤ) = y := by
        push_cast; linarith
      rwa [heq]

/-- **Private Bad Pair Theorem**:
Every non-AP member `z ∈ starFamily F u` contains a bad pair `(x, y)` with `x < y`
(meaning `x, y ∈ z \ {u}` and `{u, x, y}` is not a 3-AP) that lies in no other member of
`starFamily F u`. -/
theorem private_bad_pair {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : WellIntersecting N F) (z : Finset ℕ) (hz : z ∈ starFamily F u)
    (hnotAP : ¬ IsNonemptyAP z) :
    ∃ x y : ℕ, x < y ∧ x ∈ z ∧ y ∈ z ∧ x ≠ u ∧ y ≠ u ∧
      IsBadPairZ ((x : ℤ) - (u : ℤ)) ((y : ℤ) - (u : ℤ)) ∧
      ∀ A ∈ starFamily F u, A ≠ z → ¬ (x ∈ A ∧ y ∈ A) := by
  by_contra hno
  push_neg at hno
  let Z : Finset ℤ := z.image (fun t => (t : ℤ) - (u : ℤ))
  have huz : u ∈ z := (Finset.mem_filter.mp hz).2
  have h0Z : (0 : ℤ) ∈ Z := Finset.mem_image.mpr ⟨u, huz, by simp⟩
  have hQ : ∀ a ∈ Z, ∀ b ∈ Z, IsBadPairZ a b →
      ∀ m : ℤ, min 0 (min a b) ≤ m → m ≤ max 0 (max a b) →
        ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) ∣ m → m ∈ Z := by
    intro a ha b hb hbad m hm1 hm2 hdvd
    rcases Finset.mem_image.mp ha with ⟨x0, hx0, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y0, hy0, rfl⟩
    have hxy_ne : x0 ≠ y0 := by
      have := hbad.2.2.1; omega
    have hexA : ∃ A ∈ starFamily F u, A ≠ z ∧ x0 ∈ A ∧ y0 ∈ A := by
      by_cases hlt : x0 < y0
      · exact hno x0 y0 hlt hx0 hy0 (by have := hbad.1; omega) (by have := hbad.2.1; omega) hbad
      · have hbad' : IsBadPairZ ((y0 : ℤ) - (u : ℤ)) ((x0 : ℤ) - (u : ℤ)) := by
          rcases hbad with ⟨c1, c2, c3, c4, c5, c6⟩
          exact ⟨c2, c1, c3.symm, by omega, c6, c5⟩
        rcases hno y0 x0 (by omega) hy0 hx0 (by have := hbad.2.1; omega)
            (by have := hbad.1; omega) hbad' with ⟨A, hA, hAne, hyA, hxA⟩
        exact ⟨A, hA, hAne, hxA, hyA⟩
    rcases hexA with ⟨A, hA, hAne, hxA, hyA⟩
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have huA : u ∈ A := (Finset.mem_filter.mp hA).2
    have hzF : z ∈ F := (Finset.mem_filter.mp hz).1
    rcases hF.2 A hAF z hzF hAne with ⟨a0, d0, k0, hd0, hk0, hAP⟩
    have hu_in : u ∈ A ∩ z := Finset.mem_inter.mpr ⟨huA, huz⟩
    have hx_in : x0 ∈ A ∩ z := Finset.mem_inter.mpr ⟨hxA, hx0⟩
    have hy_in : y0 ∈ A ∩ z := Finset.mem_inter.mpr ⟨hyA, hy0⟩
    rw [hAP] at hu_in hx_in hy_in
    rcases Finset.mem_image.mp hu_in with ⟨iu, hiu, hequ⟩
    rcases Finset.mem_image.mp hx_in with ⟨ix, hix, heqx⟩
    rcases Finset.mem_image.mp hy_in with ⟨iy, hiy, heqy⟩
    simp only [mem_range] at hiu hix hiy
    have hd_x : d0 ∣ ((x0 : ℤ) - (u : ℤ)).natAbs :=
      Int.natCast_dvd.mp ⟨(ix : ℤ) - (iu : ℤ), by push_cast; nlinarith⟩
    have hd_y : d0 ∣ ((y0 : ℤ) - (u : ℤ)).natAbs :=
      Int.natCast_dvd.mp ⟨(iy : ℤ) - (iu : ℤ), by push_cast; nlinarith⟩
    have hd_g : d0 ∣ Nat.gcd ((x0 : ℤ) - (u : ℤ)).natAbs ((y0 : ℤ) - (u : ℤ)).natAbs :=
      Nat.dvd_gcd hd_x hd_y
    have hd_m : (d0 : ℤ) ∣ m := dvd_trans (Int.natCast_dvd_natCast.mpr hd_g) hdvd
    rcases hd_m with ⟨q, hq⟩
    have hlo_iu : (a0 : ℤ) ≤ m + (u : ℤ) := by
      simp only [min_le_iff] at hm1
      rcases hm1 with h | h | h <;> nlinarith
    have hhi_iu : m + (u : ℤ) ≤ (a0 : ℤ) + ((k0 - 1 : ℕ) : ℤ) * (d0 : ℤ) := by
      simp only [le_max_iff] at hm2
      have hu_le : (u : ℤ) ≤ (a0 : ℤ) + ((k0 - 1 : ℕ) : ℤ) * (d0 : ℤ) := by
        have : (iu : ℤ) ≤ ((k0 - 1 : ℕ) : ℤ) := by omega
        nlinarith
      have hx_le : (x0 : ℤ) ≤ (a0 : ℤ) + ((k0 - 1 : ℕ) : ℤ) * (d0 : ℤ) := by
        have : (ix : ℤ) ≤ ((k0 - 1 : ℕ) : ℤ) := by omega
        nlinarith
      have hy_le : (y0 : ℤ) ≤ (a0 : ℤ) + ((k0 - 1 : ℕ) : ℤ) * (d0 : ℤ) := by
        have : (iy : ℤ) ≤ ((k0 - 1 : ℕ) : ℤ) := by omega
        nlinarith
      rcases hm2 with h | h | h <;> linarith
    have hidx_nonneg : 0 ≤ (iu : ℤ) + q := by nlinarith
    have hidx_lt : ((iu : ℤ) + q).toNat < k0 := by
      have : (iu : ℤ) + q ≤ ((k0 - 1 : ℕ) : ℤ) := by nlinarith
      omega
    have hval_in : a0 + ((iu : ℤ) + q).toNat * d0 ∈ A ∩ z := by
      rw [hAP]
      exact Finset.mem_image.mpr ⟨((iu : ℤ) + q).toNat, Finset.mem_range.mpr hidx_lt, rfl⟩
    have hval_z : a0 + ((iu : ℤ) + q).toNat * d0 ∈ z := (Finset.mem_inter.mp hval_in).2
    refine Finset.mem_image.mpr ⟨a0 + ((iu : ℤ) + q).toNat * d0, hval_z, ?_⟩
    have hcast : (((iu : ℤ) + q).toNat : ℤ) = (iu : ℤ) + q := Int.toNat_of_nonneg hidx_nonneg
    push_cast
    rw [hcast]
    nlinarith
  rcases q_closure_implies_ap Z h0Z hQ with ⟨a0, d0, k0, hd0, hk0, hZeq⟩
  apply hnotAP
  have ha0_ge : 0 ≤ a0 + (u : ℤ) := by
    have hmem : a0 ∈ Z := by
      rw [hZeq]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk0, by simp⟩
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    omega
  refine ⟨(a0 + (u : ℤ)).toNat, d0, k0, hd0, hk0, ?_⟩
  ext t
  simp only [mem_image, mem_range]
  constructor
  · intro ht
    have htz : (t : ℤ) - (u : ℤ) ∈ Z := Finset.mem_image.mpr ⟨t, ht, rfl⟩
    rw [hZeq] at htz
    rcases Finset.mem_image.mp htz with ⟨i, hi, heq⟩
    refine ⟨i, Finset.mem_range.mp hi, ?_⟩
    omega
  · rintro ⟨i, hi, rfl⟩
    have hmem : a0 + (i : ℤ) * (d0 : ℤ) ∈ Z := by
      rw [hZeq]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨s, hs, hs_eq⟩
    have hts : (a0 + (u : ℤ)).toNat + i * d0 = s := by omega
    rwa [hts]

/-! ## Section 4: M-Hitting Lemma & Double-Count -/

/-- The 4-element neighborhood `{u - 2d, u - d, u + d, u + 2d}` around `u` at step `d`. -/
def nbhd4 (u d : ℕ) : Finset ℕ :=
  {u - 2 * d, u - d, u + d, u + 2 * d}

/-- **M-Hitting Lemma**: If `P` contains `{u - 2d, u - d, u + d, u + 2d}` and `P ∩ B`
is a nonempty AP with `u ∉ B`, then `M = ((range N).erase u) \ B` must hit `nbhd4 u d`
in at least 2 elements. -/
lemma centered_five_hits_M_twice {N u d : ℕ} {P B : Finset ℕ}
    (hd : 0 < d) (hlo : 2 * d ≤ u) (hhi : u + 2 * d < N)
    (hP5 : nbhd4 u d ⊆ P) (huB : u ∉ B) (hAP : IsNonemptyAP (P ∩ B)) :
    2 ≤ ((((Finset.range N).erase u) \ B) ∩ nbhd4 u d).card := by
  let M := ((Finset.range N).erase u) \ B
  have hnb4_card : (nbhd4 u d).card = 4 := by
    unfold nbhd4
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [mem_insert, mem_singleton] <;> omega
  have hnb4_sub : nbhd4 u d ⊆ (Finset.range N).erase u := by
    intro x hx
    simp only [nbhd4, mem_insert, mem_singleton] at hx
    simp only [mem_erase, mem_range]
    omega
  by_contra hlt
  push_neg at hlt
  have hB_card : 3 ≤ (nbhd4 u d ∩ B).card := by
    have hpart : (M ∩ nbhd4 u d).card + (nbhd4 u d ∩ B).card = (nbhd4 u d).card := by
      have hdisj : Disjoint (M ∩ nbhd4 u d) (nbhd4 u d ∩ B) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hxM := (Finset.mem_inter.mp h1).1
        have hxB := (Finset.mem_inter.mp h2).2
        exact (Finset.mem_sdiff.mp hxM).2 hxB
      have hunion : (M ∩ nbhd4 u d) ∪ (nbhd4 u d ∩ B) = nbhd4 u d := by
        ext x
        simp only [mem_union, mem_inter, M, mem_sdiff]
        constructor
        · rintro (⟨_, hx⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases hxB : x ∈ B
          · right; exact ⟨hx, hxB⟩
          · left; exact ⟨⟨hnb4_sub hx, hxB⟩, hx⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  rcases hAP with ⟨a, s, k, hs, hk, hPB⟩
  have hsub_PB : nbhd4 u d ∩ B ⊆ P ∩ B :=
    Finset.inter_subset_inter_left hP5
  have hadj : ((u - 2 * d) ∈ P ∩ B ∧ (u - d) ∈ P ∩ B) ∨
      ((u + d) ∈ P ∩ B ∧ (u + 2 * d) ∈ P ∩ B) := by
    by_contra h
    push_neg at h
    have hle : (nbhd4 u d ∩ B).card ≤ 2 := by
      let L2 : Finset ℕ := {u - 2 * d, u - d}
      let R2 : Finset ℕ := {u + d, u + 2 * d}
      have hL : (L2 ∩ B).card ≤ 1 := by
        by_contra h2
        have h1' : u - 2 * d ∈ L2 ∩ B ∧ u - d ∈ L2 ∩ B := by
          have hsubL : L2 ∩ B ⊆ L2 := Finset.inter_subset_left
          have hcardL : L2.card ≤ 2 := Finset.card_le_two
          have heq : L2 ∩ B = L2 := Finset.eq_of_subset_of_card_le hsubL (by omega)
          rw [heq]; simp [L2]
        exact h.1 (hsub_PB (Finset.mem_inter.mpr ⟨by simp [nbhd4], (Finset.mem_inter.mp h1'.1).2⟩))
                  (hsub_PB (Finset.mem_inter.mpr ⟨by simp [nbhd4], (Finset.mem_inter.mp h1'.2).2⟩))
      have hR : (R2 ∩ B).card ≤ 1 := by
        by_contra h2
        have h1' : u + d ∈ R2 ∩ B ∧ u + 2 * d ∈ R2 ∩ B := by
          have hsubR : R2 ∩ B ⊆ R2 := Finset.inter_subset_left
          have hcardR : R2.card ≤ 2 := Finset.card_le_two
          have heq : R2 ∩ B = R2 := Finset.eq_of_subset_of_card_le hsubR (by omega)
          rw [heq]; simp [R2]
        exact h.2 (hsub_PB (Finset.mem_inter.mpr ⟨by simp [nbhd4], (Finset.mem_inter.mp h1'.1).2⟩))
                  (hsub_PB (Finset.mem_inter.mpr ⟨by simp [nbhd4], (Finset.mem_inter.mp h1'.2).2⟩))
      have hcov : nbhd4 u d ∩ B ⊆ (L2 ∩ B) ∪ (R2 ∩ B) := by
        intro x hx
        simp only [nbhd4, L2, R2, mem_union, mem_inter, mem_insert, mem_singleton] at hx ⊢
        rcases hx with ⟨h1 | h2 | h3 | h4, hxB⟩
        · left; exact ⟨Or.inl h1, hxB⟩
        · left; exact ⟨Or.inr h2, hxB⟩
        · right; exact ⟨Or.inl h3, hxB⟩
        · right; exact ⟨Or.inr h4, hxB⟩
      calc (nbhd4 u d ∩ B).card ≤ ((L2 ∩ B) ∪ (R2 ∩ B)).card := Finset.card_le_card hcov
        _ ≤ (L2 ∩ B).card + (R2 ∩ B).card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    omega
  have hleft_ex : ∃ xl ∈ P ∩ B, xl < u := by
    by_contra h
    push_neg at h
    have hsubR : nbhd4 u d ∩ B ⊆ {u + d, u + 2 * d} := by
      intro x hx
      have hxPB := hsub_PB hx
      have hge := h x hxPB
      simp only [nbhd4, mem_inter, mem_insert, mem_singleton] at hx ⊢
      omega
    have := Finset.card_le_card hsubR
    have : ({u + d, u + 2 * d} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have hright_ex : ∃ xr ∈ P ∩ B, u < xr := by
    by_contra h
    push_neg at h
    have hsubL : nbhd4 u d ∩ B ⊆ {u - 2 * d, u - d} := by
      intro x hx
      have hxPB := hsub_PB hx
      have hle := h x hxPB
      simp only [nbhd4, mem_inter, mem_insert, mem_singleton] at hx ⊢
      omega
    have := Finset.card_le_card hsubL
    have : ({u - 2 * d, u - d} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  rcases hleft_ex with ⟨xl, hxl, hxl_lt⟩
  rcases hright_ex with ⟨xr, hxr, hxr_gt⟩
  rw [hPB] at hxl hxr hadj
  rcases Finset.mem_image.mp hxl with ⟨il, hil, heql⟩
  rcases Finset.mem_image.mp hxr with ⟨ir, hir, heqr⟩
  simp only [mem_range] at hil hir
  have ha_lt_u : a < u := by omega
  have hu_lt_max : u < a + (k - 1) * s := by
    have : ir ≤ k - 1 := by omega
    have : ir * s ≤ (k - 1) * s := Nat.mul_le_mul_right s this
    omega
  have hs_dvd_ua : s ∣ (u - a) := by
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Finset.mem_image.mp h1 with ⟨i1, _, heq1⟩
      rcases Finset.mem_image.mp h2 with ⟨i2, _, heq2⟩
      have hs_d : s ∣ d := ⟨i2 - i1, by
        have : i1 ≤ i2 := by nlinarith
        have hsub : (i2 - i1) * s = i2 * s - i1 * s := Nat.sub_mul i2 i1 s
        omega⟩
      have hs_ud : s ∣ (u - d - a) := ⟨i2, by omega⟩
      have hsum : u - a = (u - d - a) + d := by omega
      rw [hsum]
      exact Nat.dvd_add hs_ud hs_d
    · rcases Finset.mem_image.mp h1 with ⟨i1, _, heq1⟩
      rcases Finset.mem_image.mp h2 with ⟨i2, _, heq2⟩
      have hs_d : s ∣ d := ⟨i2 - i1, by
        have : i1 ≤ i2 := by nlinarith
        have hsub : (i2 - i1) * s = i2 * s - i1 * s := Nat.sub_mul i2 i1 s
        omega⟩
      have hs_ud : s ∣ (u + d - a) := ⟨i1, by omega⟩
      have hsub : u - a = (u + d - a) - d := by omega
      rw [hsub]
      exact Nat.dvd_sub hs_ud hs_d
  rcases hs_dvd_ua with ⟨q, hq⟩
  have hq_lt : q < k := by
    have : q * s < (k - 1) * s := by omega
    have : q < k - 1 := lt_of_mul_lt_mul_right this (Nat.zero_le s)
    omega
  have hu_in : u ∈ P ∩ B := by
    rw [hPB]
    exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq_lt, by omega⟩
  exact huB (Finset.mem_inter.mp hu_in).2

/-- **M-Hitting Double-Count**: If every `d ∈ D` satisfies `0 < d`, `2*d ≤ u`,
and `|M ∩ nbhd4 u d| ≥ 2`, then `D.card ≤ M.card`. -/
lemma double_count_D_le_M {u : ℕ} (M D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ 2 * d ≤ u ∧ 2 ≤ (M ∩ nbhd4 u d).card) :
    D.card ≤ M.card := by
  let E := (M ×ˢ D).filter (fun p => p.1 ∈ nbhd4 u p.2)
  have hlow : 2 * D.card ≤ E.card := by
    have hbi : E = D.biUnion (fun d => (M ∩ nbhd4 u d).image (fun x => (x, d))) := by
      ext ⟨x, d⟩
      simp only [E, mem_filter, mem_product, mem_biUnion, mem_image, mem_inter]
      constructor
      · rintro ⟨⟨hxM, hdD⟩, hxnb⟩; exact ⟨d, hdD, x, ⟨hxM, hxnb⟩, rfl⟩
      · rintro ⟨d', hdD, x', ⟨hxM, hxnb⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨hxM, hdD⟩, hxnb⟩
    rw [hbi, Finset.card_biUnion]
    · calc 2 * D.card = D.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ D.sum (fun d => ((M ∩ nbhd4 u d).image (fun x => (x, d))).card) := by
            refine Finset.sum_le_sum (fun d hd => ?_)
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
            exact (hD d hd).2.2
    · intro d1 _ d2 _ hne
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm
  have hhigh : E.card ≤ 2 * M.card := by
    have hbi : E = M.biUnion (fun x => (D.filter (fun d => x ∈ nbhd4 u d)).image (fun d => (x, d))) := by
      ext ⟨x, d⟩
      simp only [E, mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨hxM, hdD⟩, hxnb⟩; exact ⟨x, hxM, d, ⟨hdD, hxnb⟩, rfl⟩
      · rintro ⟨x', hxM, d', ⟨hdD, hxnb⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨hxM, hdD⟩, hxnb⟩
    rw [hbi, Finset.card_biUnion]
    · calc M.sum (fun x => ((D.filter (fun d => x ∈ nbhd4 u d)).image (fun d => (x, d))).card)
          ≤ M.sum (fun _ => 2) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
            let dist := Int.natAbs ((x : ℤ) - (u : ℤ))
            have hsub : D.filter (fun d => x ∈ nbhd4 u d) ⊆ {dist, dist / 2} := by
              intro d hd
              simp only [mem_filter, nbhd4, mem_insert, mem_singleton] at hd ⊢
              have hd2 := (hD d hd.1).2.1
              rcases hd.2 with h1 | h2 | h3 | h4 <;> dsimp [dist] <;> omega
            exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    · intro x1 _ x2 _ hne
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  omega

/-! ## Section 5: AP Decomposition & Master Counting Lemma -/

/-- Canonical representation of an AP `P` of size `≥ 4` containing `u`. -/
lemma ap_unique_rep {u : ℕ} {P : Finset ℕ} (huP : u ∈ P) (hcard : 4 ≤ P.card)
    (hAP : IsNonemptyAP P) :
    ∃ d l r : ℕ, 0 < d ∧ 3 ≤ l + r ∧ l * d ≤ u ∧
      P = (Finset.Icc (-(l : ℤ)) (r : ℤ)).image (fun t => ((u : ℤ) + t * (d : ℤ)).toNat) := by
  rcases hAP with ⟨a, d, k, hd, _, hPeq⟩
  have hk4 : 4 ≤ k := by
    have hcard_eq : P.card = k := by
      rw [hPeq, Finset.card_image_of_injective _ (fun _ _ h => by nlinarith), Finset.card_range]
    omega
  have hu_in : u ∈ (Finset.range k).image (fun i => a + i * d) := hPeq ▸ huP
  rcases Finset.mem_image.mp hu_in with ⟨iu, hiu, hequ⟩
  simp only [mem_range] at hiu
  refine ⟨d, iu, k - 1 - iu, hd, by omega, by nlinarith, ?_⟩
  rw [hPeq]
  ext x
  simp only [mem_image, mem_range, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i : ℤ) - (iu : ℤ), ⟨by omega, by omega⟩, ?_⟩
    have h1 : (u : ℤ) + ((i : ℤ) - (iu : ℤ)) * (d : ℤ) = ((a + i * d : ℕ) : ℤ) := by
      push_cast; nlinarith
    rw [h1]; rfl
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨((iu : ℤ) + t).toNat, by omega, ?_⟩
    have hnn : 0 ≤ (iu : ℤ) + t := by omega
    have hcast : (((iu : ℤ) + t).toNat : ℤ) = (iu : ℤ) + t := Int.toNat_of_nonneg hnn
    have h1 : (u : ℤ) + t * (d : ℤ) = ((a + ((iu : ℤ) + t).toNat * d : ℕ) : ℤ) := by
      push_cast; rw [hcast]; nlinarith
    rw [h1]; rfl

/-- Ordered bad pairs `(x, y)` in `Finset.range N` with `x < y`, `x ≠ u`, `y ≠ u`,
and `{u, x, y}` not a 3-AP. -/
def allBadPairs (N u : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N) ×ˢ (Finset.range N)).filter (fun p =>
    p.1 < p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u ∧ IsBadPairZ ((p.1 : ℤ) - (u : ℤ)) ((p.2 : ℤ) - (u : ℤ)))

/-- Helper: a 3-element set `{u, x, y}` with `IsBadPairZ (x - u) (y - u)` is NOT an AP. -/
lemma bad_triple_not_ap {u x y : ℕ} (hbad : IsBadPairZ ((x : ℤ) - (u : ℤ)) ((y : ℤ) - (u : ℤ))) :
    ¬ IsNonemptyAP ({u, x, y} : Finset ℕ) := by
  rintro ⟨a, d, k, hd, _, hEq⟩
  have hcard : ({u, x, y} : Finset ℕ).card = 3 := by
    rcases hbad with ⟨c1, c2, c3, _, _, _⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [mem_insert, mem_singleton] <;> omega
  have hk3 : k = 3 := by
    have : ({u, x, y} : Finset ℕ).card = k := by
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by nlinarith), Finset.card_range]
    omega
  subst hk3
  have hset : (Finset.range 3).image (fun i => a + i * d) = {a, a + d, a + 2 * d} := by
    ext t; simp only [mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
  rw [hset] at hEq
  have hu : u ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := hEq ▸ by simp
  have hx : x ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := hEq ▸ by simp
  have hy : y ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := hEq ▸ by simp
  simp only [mem_insert, mem_singleton] at hu hx hy
  rcases hbad with ⟨c1, c2, c3, c4, c5, c6⟩
  rcases hu with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> omega

/-- Helper: ordered pairs `{(a, b) ∈ S × S : a < b}` have cardinality `S.card.choose 2`. -/
lemma card_ordered_pairs (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = S.card.choose 2 := by
  have hbij : ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_powersetCard] at hp ⊢
      refine ⟨by intro t ht; simp at ht; rcases ht with rfl | rfl; exact hp.1.1; exact hp.1.2, ?_⟩
      rw [Finset.card_pair (by omega)]
    · intro p1 hp1 p2 hp2 heq
      simp only [mem_filter] at hp1 hp2
      have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ by simp
      have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ by simp
      have h3 : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ by simp
      have h4 : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
      ext <;> omega
    · intro s hs
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
      have hsub := (Finset.mem_powersetCard.mp hs).1
      have ha := hsub (by simp)
      have hb := hsub (by simp)
      by_cases hlt : a < b
      · exact ⟨(a, b), by simp [ha, hb, hlt], rfl⟩
      · exact ⟨(b, a), by simp [ha, hb, show b < a by omega], by ext t; simp [or_comm]⟩
  rw [hbij, Finset.card_powersetCard]

/-- Master counting lemma for `starFamily F u` relative to an arbitrary forbidden set
`M ⊆ (Finset.range N).erase u`. -/
theorem master_starred_counting {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : WellIntersecting N F) (hu : u < N)
    (M : Finset ℕ) (hMsub : M ⊆ (Finset.range N).erase u)
    (hno2 : ∀ m ∈ M, ({u, m} : Finset ℕ) ∉ starFamily F u)
    (hno3 : ∀ m1 ∈ M, ∀ m2 ∈ M, m1 < m2 → ({u, m1, m2} : Finset ℕ) ∉ starFamily F u) :
    let Fu := starFamily F u
    let D_active := (Finset.Icc 1 N).filter (fun d =>
      2 * d ≤ u ∧ u + 2 * d < N ∧
      ∃ P ∈ Fu, IsNonemptyAP P ∧ 4 ≤ P.card ∧ nbhd4 u d ⊆ P)
    Fu.card + M.card ≤ N.choose 2 + (if ({u} : Finset ℕ) ∈ Fu then 1 else 0) + D_active.card := by
  classical
  intro Fu D_active
  let S_sm := Fu.filter (fun A => A.card ≤ 3)
  let P_ap := Fu.filter (fun A => 4 ≤ A.card ∧ IsNonemptyAP A)
  let C_non := Fu.filter (fun A => 4 ≤ A.card ∧ ¬ IsNonemptyAP A)
  have hFu_card : Fu.card = S_sm.card + P_ap.card + C_non.card := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := Fu) (p := fun A => A.card ≤ 3)
    have h2 := Finset.filter_card_add_filter_neg_card_eq_card
      (s := Fu.filter (fun A => ¬ A.card ≤ 3)) (p := fun A => IsNonemptyAP A)
    have hPeq : P_ap = (Fu.filter (fun A => ¬ A.card ≤ 3)).filter (fun A => IsNonemptyAP A) := by
      ext A; simp only [P_ap, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> omega
    have hCeq : C_non = (Fu.filter (fun A => ¬ A.card ≤ 3)).filter (fun A => ¬ IsNonemptyAP A) := by
      ext A; simp only [C_non, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> omega
    rw [hPeq, hCeq]
    omega
  let BadAll := allBadPairs N u
  let BadM := BadAll.filter (fun p => p.1 ∈ M ∧ p.2 ∈ M)
  let Kill_alive := BadAll.filter (fun p =>
    ¬ (p.1 ∈ M ∧ p.2 ∈ M) ∧ ∃ A ∈ P_ap ∪ C_non, p.1 ∈ A ∧ p.2 ∈ A)
  have hS_sm_le : S_sm.card + M.card + M.card.choose 2 + Kill_alive.card ≤
      N.choose 2 + (if ({u} : Finset ℕ) ∈ Fu then 1 else 0) := by
    let S1 := S_sm.filter (fun A => A.card = 1)
    let S2 := S_sm.filter (fun A => A.card = 2)
    let S3 := S_sm.filter (fun A => A.card = 3)
    have hS123 : S_sm.card = S1.card + S2.card + S3.card := by
      have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun A h1 h2 => by
        simp only [S1, S2, mem_filter] at h1 h2; omega)
      have hdisj123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr (fun A h1 h2 => by
        simp only [S1, S2, S3, mem_union, mem_filter] at h1 h2; rcases h1 with h | h <;> omega)
      have hunion : S_sm = (S1 ∪ S2) ∪ S3 := by
        ext A
        simp only [S_sm, S1, S2, S3, mem_union, mem_filter]
        constructor
        · intro h
          have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, (Finset.mem_filter.mp h.1).2⟩
          have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
          rcases this with c | c | c
          · left; left; exact ⟨h, c⟩
          · left; right; exact ⟨h, c⟩
          · right; exact ⟨h, c⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      rw [hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
    have hS1 : S1.card ≤ if ({u} : Finset ℕ) ∈ Fu then 1 else 0 := by
      split_ifs with hsing
      · have hsub : S1 ⊆ {{u}} := by
          intro A hA
          simp only [S1, S_sm, mem_filter, mem_singleton] at hA ⊢
          have huA : u ∈ A := (Finset.mem_filter.mp hA.1.1).2
          exact (Finset.card_eq_one.mp hA.2).elim (fun _ hx => by
            subst hx; simp at huA; subst huA; rfl)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · have h0 : S1 = ∅ := by
          ext A
          simp only [S1, S_sm, mem_filter, mem_empty_iff_false, iff_false]
          rintro ⟨⟨hAFu, _⟩, hc1⟩
          have huA : u ∈ A := (Finset.mem_filter.mp hAFu).2
          rcases Finset.card_eq_one.mp hc1 with ⟨_, rfl⟩
          simp at huA; subst huA; exact hsing hAFu
        rw [h0]; simp
    have hS2 : S2.card + M.card ≤ N - 1 := by
      let U2 := ((Finset.range N).erase u) \ M
      have hinj : S2.card ≤ U2.card := by
        have hsub : S2 ⊆ U2.image (fun x => ({u, x} : Finset ℕ)) := by
          intro A hA
          simp only [S2, S_sm, mem_filter, mem_image, U2, mem_sdiff, mem_erase, mem_range] at hA ⊢
          have huA : u ∈ A := (Finset.mem_filter.mp hA.1.1).2
          have hAsub : A ⊆ Finset.range N := hF.1 A (Finset.mem_filter.mp hA.1.1).1
          have h1 : (A.erase u).card = 1 := by
            rw [Finset.card_erase_of_mem huA, hA.2]
          rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
          have hxA : x ∈ A.erase u := hx ▸ Finset.mem_singleton_self x
          have hxu : x ≠ u := (Finset.mem_erase.mp hxA).1
          have hxN : x < N := Finset.mem_range.mp (hAsub (Finset.mem_erase.mp hxA).2)
          have hAeq : A = {u, x} := by
            ext t
            simp only [mem_insert, mem_singleton]
            constructor
            · intro ht
              by_cases htu : t = u
              · left; exact htu
              · right
                have : t ∈ A.erase u := Finset.mem_erase.mpr ⟨htu, ht⟩
                rw [hx, mem_singleton] at this; exact this
            · rintro (rfl | rfl)
              · exact huA
              · exact (Finset.mem_erase.mp hxA).2
          refine ⟨x, ⟨⟨hxu, hxN⟩, ?_⟩, hAeq.symm⟩
          intro hxM
          exact hno2 x hxM (hAeq ▸ hA.1.1)
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hU2 : U2.card + M.card = N - 1 := by
        rw [Finset.card_sdiff hMsub, Finset.card_erase_of_mem (Finset.mem_range.mpr hu),
            Finset.card_range]
        have hMle : M.card ≤ N - 1 := by
          calc M.card ≤ ((Finset.range N).erase u).card := Finset.card_le_card hMsub
            _ = N - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
        omega
      omega
    have hS3 : S3.card + M.card.choose 2 + Kill_alive.card ≤ (N - 1).choose 2 := by
      let PairsAll := (((Finset.range N).erase u) ×ˢ ((Finset.range N).erase u)).filter (fun p => p.1 < p.2)
      let PairsM := (M ×ˢ M).filter (fun p => p.1 < p.2)
      let PairsS3 := PairsAll.filter (fun p => ({u, p.1, p.2} : Finset ℕ) ∈ S3)
      have hPairsAll : PairsAll.card = (N - 1).choose 2 := by
        rw [card_ordered_pairs, Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
      have hPairsM : PairsM.card = M.card.choose 2 := card_ordered_pairs M
      have hS3_le_PairsS3 : S3.card ≤ PairsS3.card := by
        have hsub : S3 ⊆ PairsS3.image (fun p => ({u, p.1, p.2} : Finset ℕ)) := by
          intro A hA
          have hA_mem := hA
          simp only [S3, S_sm, mem_filter] at hA
          have huA : u ∈ A := (Finset.mem_filter.mp hA.1.1).2
          have hAsub : A ⊆ Finset.range N := hF.1 A (Finset.mem_filter.mp hA.1.1).1
          have h2 : (A.erase u).card = 2 := by rw [Finset.card_erase_of_mem huA, hA.2]
          rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hAe⟩
          have ha' : a ∈ A.erase u := hAe ▸ by simp
          have hb' : b ∈ A.erase u := hAe ▸ by simp
          have ha_er : a ∈ (Finset.range N).erase u :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha').1, hAsub (Finset.mem_erase.mp ha').2⟩
          have hb_er : b ∈ (Finset.range N).erase u :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb').1, hAsub (Finset.mem_erase.mp hb').2⟩
          have hAeq : A = {u, a, b} := by
            ext t; simp only [mem_insert, mem_singleton]
            constructor
            · intro ht
              by_cases htu : t = u
              · left; exact htu
              · right
                have : t ∈ A.erase u := Finset.mem_erase.mpr ⟨htu, ht⟩
                rw [hAe] at this; simp at this; exact this
            · rintro (rfl | rfl | rfl)
              · exact huA
              · exact (Finset.mem_erase.mp ha').2
              · exact (Finset.mem_erase.mp hb').2
          rw [Finset.mem_image]
          by_cases hlt : a < b
          · refine ⟨(a, b), ?_, hAeq.symm⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_er, hb_er⟩, hlt⟩,
              hAeq ▸ hA_mem⟩
          · have hAeq' : A = {u, b, a} := by rw [hAeq]; ext t; simp; tauto
            refine ⟨(b, a), ?_, hAeq'.symm⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb_er, ha_er⟩,
              by omega⟩, hAeq' ▸ hA_mem⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hsub1 : PairsS3 ⊆ PairsAll := Finset.filter_subset _ _
      have hsub2 : PairsM ⊆ PairsAll := by
        intro p hp
        simp only [PairsM, PairsAll, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hMsub hp.1.1, hMsub hp.1.2⟩, hp.2⟩
      have hsub3 : Kill_alive ⊆ PairsAll := by
        intro p hp
        simp only [Kill_alive, BadAll, allBadPairs, PairsAll, mem_filter, mem_product, mem_erase] at hp ⊢
        exact ⟨⟨⟨hp.1.2.2.1, hp.1.1.1⟩, ⟨hp.1.2.2.2.1, hp.1.1.2⟩⟩, hp.1.2.1⟩
      have hdisj12 : Disjoint PairsS3 PairsM := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [PairsS3, PairsM, S3, S_sm, mem_filter, mem_product] at h1 h2
        exact hno3 p.1 h2.1.1 p.2 h2.1.2 h2.2 h1.2.1.1
      have hdisj13 : Disjoint PairsS3 Kill_alive := by
        rw [Finset.disjoint_left]
        intro p h1 h3
        simp only [PairsS3, Kill_alive, BadAll, allBadPairs, S3, S_sm, mem_filter] at h1 h3
        rcases h3.2.2 with ⟨A, hA, hp1A, hp2A⟩
        have hAFu : A ∈ Fu := by
          simp only [P_ap, C_non, mem_union, mem_filter] at hA
          rcases hA with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hA4 : 4 ≤ A.card := by
          simp only [P_ap, C_non, mem_union, mem_filter] at hA
          rcases hA with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
        have hne : ({u, p.1, p.2} : Finset ℕ) ≠ A := by
          intro heq
          have : ({u, p.1, p.2} : Finset ℕ).card ≤ 3 := by
            calc ({u, p.1, p.2} : Finset ℕ).card ≤ 1 + ({p.1, p.2} : Finset ℕ).card :=
                  Finset.card_insert_le _ _
              _ ≤ 3 := by have := Finset.card_le_two (a := p.1) (b := p.2); omega
          rw [heq] at this; omega
        have hAP := hF.2 {u, p.1, p.2} (Finset.mem_filter.mp h1.2.1.1).1
          A (Finset.mem_filter.mp hAFu).1 hne
        have huA : u ∈ A := (Finset.mem_filter.mp hAFu).2
        have hinter : ({u, p.1, p.2} : Finset ℕ) ∩ A = {u, p.1, p.2} := by
          rw [Finset.inter_eq_left]
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        rw [hinter] at hAP
        exact bad_triple_not_ap h3.1.2.2.2.2 hAP
      have hdisj23 : Disjoint PairsM Kill_alive := by
        rw [Finset.disjoint_left]
        intro p h2 h3
        simp only [PairsM, Kill_alive, mem_filter, mem_product] at h2 h3
        exact h3.2.1 h2.1
      have hdisj123 : Disjoint (PairsS3 ∪ PairsM) Kill_alive :=
        Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
      have hunion : (PairsS3 ∪ PairsM) ∪ Kill_alive ⊆ PairsAll :=
        Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3
      calc S3.card + M.card.choose 2 + Kill_alive.card
          ≤ PairsS3.card + PairsM.card + Kill_alive.card := by rw [hPairsM]; omega
        _ = (PairsS3 ∪ PairsM).card + Kill_alive.card := by rw [Finset.card_union_of_disjoint hdisj12]
        _ = ((PairsS3 ∪ PairsM) ∪ Kill_alive).card := (Finset.card_union_of_disjoint hdisj123).symm
        _ ≤ PairsAll.card := Finset.card_le_card hunion
        _ = (N - 1).choose 2 := hPairsAll
    have hchoose : N.choose 2 = (N - 1) + (N - 1).choose 2 := by
      cases N with
      | zero => omega
      | succ n =>
        simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
        ring
    omega
  have hw_ex : ∀ z ∈ C_non, ∃ p ∈ BadAll, p.1 ∈ z ∧ p.2 ∈ z ∧
      ∀ A ∈ Fu, A ≠ z → ¬ (p.1 ∈ A ∧ p.2 ∈ A) := by
    intro z hz
    simp only [C_non, mem_filter] at hz
    rcases private_bad_pair hF z hz.1 hz.2.2 with ⟨x, y, hxy, hxz, hyz, hxu, hyu, hbad, hpriv⟩
    have hzsub := hF.1 z (Finset.mem_filter.mp hz.1).1
    refine ⟨(x, y), ?_, hxz, hyz, hpriv⟩
    simp only [BadAll, allBadPairs, mem_filter, mem_product, mem_range]
    exact ⟨⟨Finset.mem_range.mp (hzsub hxz), Finset.mem_range.mp (hzsub hyz)⟩, hxy, hxu, hyu, hbad⟩
  choose w hw_mem hw1 hw2 hw_priv using hw_ex
  let W_C : Finset (ℕ × ℕ) := C_non.attach.image (fun z => w z.1 z.2)
  have hW_C_card : W_C.card = C_non.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro z1 z2 heq
      ext
      by_contra hne
      have hpriv := hw_priv z1.1 z1.2 z2.1 (Finset.mem_filter.mp z2.2).1 (Ne.symm hne)
      exact hpriv ⟨heq ▸ hw1 z2.1 z2.2, heq ▸ hw2 z2.1 z2.2⟩
  let P_of_d : ℕ → Finset (Finset ℕ) := fun d =>
    P_ap.filter (fun P => ∃ l r : ℕ, 3 ≤ l + r ∧ l * d ≤ u ∧
      P = (Finset.Icc (-(l : ℤ)) (r : ℤ)).image (fun t => ((u : ℤ) + t * (d : ℤ)).toNat))
  have hP_cover : P_ap ⊆ (Finset.Icc 1 N).biUnion P_of_d := by
    intro P hP
    have hP_mem := hP
    simp only [P_ap, mem_filter] at hP
    have huP : u ∈ P := (Finset.mem_filter.mp hP.1).2
    rcases ap_unique_rep huP hP.2.1 hP.2.2 with ⟨d, l, r, hd, hlr, hld, hPeq⟩
    have hdN : d ≤ N := by
      have hPsub := hF.1 P (Finset.mem_filter.mp hP.1).1
      by_cases hl1 : 1 ≤ l
      · have : u - d ∈ P := by
          rw [hPeq]; refine Finset.mem_image.mpr ⟨-1, by simp only [mem_Icc]; omega, by omega⟩
        omega
      · have hr1 : 1 ≤ r := by omega
        have : u + d ∈ P := by
          rw [hPeq]; refine Finset.mem_image.mpr ⟨1, by simp only [mem_Icc]; omega, by omega⟩
        have := Finset.mem_range.mp (hPsub this)
        omega
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd, hdN⟩,
      Finset.mem_filter.mpr ⟨hP_mem, l, r, hlr, hld, hPeq⟩⟩
  let S_of_d : ℕ → Finset (ℕ × ℕ) := fun d =>
    ((Finset.range N) ×ˢ (Finset.range N)).filter (fun q =>
      3 ≤ q.1 + q.2 ∧ q.1 * d ≤ u ∧
      (Finset.Icc (-(q.1 : ℤ)) (q.2 : ℤ)).image (fun t => ((u : ℤ) + t * (d : ℤ)).toNat) ∈ P_of_d d)
  let PB_of_d : ℕ → Finset (ℕ × ℕ) := fun d =>
    (primBad (S_of_d d)).image (fun p =>
      (((u : ℤ) + p.1 * (d : ℤ)).toNat, ((u : ℤ) + p.2 * (d : ℤ)).toNat))
  have hPd_le_Sd : ∀ d ∈ Finset.Icc 1 N, (P_of_d d).card ≤ (S_of_d d).card := by
    intro d hd
    simp only [mem_Icc] at hd
    have hsub : P_of_d d ⊆ (S_of_d d).image
        (fun q => (Finset.Icc (-(q.1 : ℤ)) (q.2 : ℤ)).image (fun t => ((u : ℤ) + t * (d : ℤ)).toNat)) := by
      intro P hP
      have hP' := hP
      simp only [P_of_d, P_ap, mem_filter] at hP'
      rcases hP'.2 with ⟨l, r, hlr, hld, hPeq⟩
      have hlN : l < N := by nlinarith
      have hrN : r < N := by
        have hPsub := hF.1 P (Finset.mem_filter.mp hP'.1.1).1
        have hmem : u + r * d ∈ P := by
          rw [hPeq]
          refine Finset.mem_image.mpr ⟨(r : ℤ), by simp only [mem_Icc]; omega, by omega⟩
        have := Finset.mem_range.mp (hPsub hmem)
        nlinarith
      refine Finset.mem_image.mpr ⟨(l, r), ?_, hPeq.symm⟩
      simp only [S_of_d, mem_filter, mem_product, mem_range]
      exact ⟨⟨hlN, hrN⟩, hlr, hld, hPeq ▸ hP⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hPB_props : ∀ d ∈ Finset.Icc 1 N,
      (primBad (S_of_d d)).card = (PB_of_d d).card ∧
      (∀ p ∈ PB_of_d d, p ∈ BadAll ∧
        Nat.gcd ((p.1 : ℤ) - (u : ℤ)).natAbs ((p.2 : ℤ) - (u : ℤ)).natAbs = d ∧
        ∃ P ∈ P_ap, p.1 ∈ P ∧ p.2 ∈ P) := by
    intro d hd
    simp only [mem_Icc] at hd
    have hmem_P : ∀ q ∈ S_of_d d, ∀ t : ℤ, -(q.1 : ℤ) ≤ t → t ≤ (q.2 : ℤ) →
        0 ≤ (u : ℤ) + t * (d : ℤ) ∧
        ((u : ℤ) + t * (d : ℤ)).toNat ∈
          (Finset.Icc (-(q.1 : ℤ)) (q.2 : ℤ)).image (fun s => ((u : ℤ) + s * (d : ℤ)).toNat) := by
      intro q hq t ht1 ht2
      simp only [S_of_d, mem_filter] at hq
      have hnn : 0 ≤ (u : ℤ) + t * (d : ℤ) := by nlinarith
      exact ⟨hnn, Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht2⟩, rfl⟩⟩
    constructor
    · refine (Finset.card_image_of_injOn ?_).symm
      intro p1 hp1 p2 hp2 heq
      simp only [mem_coe, mem_primBad_iff] at hp1 hp2
      rcases hp1 with ⟨_, _, _, q1, hq1, hq1a, hq1b⟩
      rcases hp2 with ⟨_, _, _, q2, hq2, hq2a, hq2b⟩
      have hnn1a := (hmem_P q1 hq1 p1.1 hq1a (by omega)).1
      have hnn1b := (hmem_P q1 hq1 p1.2 (by omega) hq1b).1
      have hnn2a := (hmem_P q2 hq2 p2.1 hq2a (by omega)).1
      have hnn2b := (hmem_P q2 hq2 p2.2 (by omega) hq2b).1
      rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have e1' : (u : ℤ) + p1.1 * (d : ℤ) = (u : ℤ) + p2.1 * (d : ℤ) := by omega
      have e2' : (u : ℤ) + p1.2 * (d : ℤ) = (u : ℤ) + p2.2 * (d : ℤ) := by omega
      ext <;> nlinarith
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨ab, hab, rfl⟩
      rw [mem_primBad_iff] at hab
      rcases hab with ⟨hab_lt, hbad, hgcd, q, hqS, hqa, hqb⟩
      have hP_in_Pd : (Finset.Icc (-(q.1 : ℤ)) (q.2 : ℤ)).image
          (fun s => ((u : ℤ) + s * (d : ℤ)).toNat) ∈ P_of_d d := (Finset.mem_filter.mp hqS).2.2.2
      have hP_in_Pap : (Finset.Icc (-(q.1 : ℤ)) (q.2 : ℤ)).image
          (fun s => ((u : ℤ) + s * (d : ℤ)).toNat) ∈ P_ap := (Finset.mem_filter.mp hP_in_Pd).1
      have hP_sub : (Finset.Icc (-(q.1 : ℤ)) (q.2 : ℤ)).image
          (fun s => ((u : ℤ) + s * (d : ℤ)).toNat) ⊆ Finset.range N :=
        hF.1 _ (Finset.mem_filter.mp (Finset.mem_filter.mp hP_in_Pap).1).1
      have ⟨hnn1, hmem1⟩ := hmem_P q hqS ab.1 hqa (by omega)
      have ⟨hnn2, hmem2⟩ := hmem_P q hqS ab.2 (by omega) hqb
      have hdiff1 : ((((u : ℤ) + ab.1 * (d : ℤ)).toNat : ℕ) : ℤ) - (u : ℤ) = ab.1 * (d : ℤ) := by omega
      have hdiff2 : ((((u : ℤ) + ab.2 * (d : ℤ)).toNat : ℕ) : ℤ) - (u : ℤ) = ab.2 * (d : ℤ) := by omega
      refine ⟨?_, ?_, _, hP_in_Pap, hmem1, hmem2⟩
      · simp only [BadAll, allBadPairs, mem_filter, mem_product, mem_range]
        refine ⟨⟨Finset.mem_range.mp (hP_sub hmem1), Finset.mem_range.mp (hP_sub hmem2)⟩,
          by nlinarith, by rcases hbad with ⟨c1, _⟩; nlinarith,
          by rcases hbad with ⟨_, c2, _⟩; nlinarith, ?_⟩
        rw [hdiff1, hdiff2]
        rcases hbad with ⟨c1, c2, c3, c4, c5, c6⟩
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      · rw [hdiff1, hdiff2, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
            Nat.gcd_mul_right, hgcd, one_mul]
  have hPB_disj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) PB_of_d := by
    intro d1 hd1 d2 hd2 hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have g1 := ((hPB_props d1 hd1).2 p hp1).2.1
    have g2 := ((hPB_props d2 hd2).2 p hp2).2.1
    exact hne (g1.symm.trans g2)
  have hWC_disj : Disjoint W_C ((Finset.Icc 1 N).biUnion PB_of_d) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨z, hz⟩, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨d, hd, hpd⟩
    rcases ((hPB_props d hd).2 _ hpd).2.2 with ⟨P, hPap, hp1P, hp2P⟩
    have hPFu : P ∈ Fu := (Finset.mem_filter.mp hPap).1
    have hPz : P ≠ z := by
      intro heq
      subst heq
      exact (Finset.mem_filter.mp hz).2.2 (Finset.mem_filter.mp hPap).2.2
    exact hw_priv z hz P hPFu hPz ⟨hp1P, hp2P⟩
  have hall_sub : W_C ∪ (Finset.Icc 1 N).biUnion PB_of_d ⊆ Kill_alive ∪ BadM := by
    intro p hp
    simp only [mem_union] at hp ⊢
    have hInBad : p ∈ BadAll ∧ ∃ A ∈ P_ap ∪ C_non, p.1 ∈ A ∧ p.2 ∈ A := by
      rcases hp with hW | hB
      · rcases Finset.mem_image.mp hW with ⟨⟨z, hz⟩, _, rfl⟩
        exact ⟨hw_mem z hz, z, Finset.mem_union_right _ hz, hw1 z hz, hw2 z hz⟩
      · rcases Finset.mem_biUnion.mp hB with ⟨d, hd, hpd⟩
        rcases (hPB_props d hd).2 p hpd with ⟨hbad, _, P, hPap, hp1, hp2⟩
        exact ⟨hbad, P, Finset.mem_union_left _ hPap, hp1, hp2⟩
    by_cases hM : p.1 ∈ M ∧ p.2 ∈ M
    · right; exact Finset.mem_filter.mpr ⟨hInBad.1, hM⟩
    · left; exact Finset.mem_filter.mpr ⟨hInBad.1, hM, hInBad.2⟩
  have hBadM_le : BadM.card ≤ M.card.choose 2 := by
    let PairsM := (M ×ˢ M).filter (fun p => p.1 < p.2)
    have hsub : BadM ⊆ PairsM := by
      intro p hp
      simp only [BadM, BadAll, allBadPairs, PairsM, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.2, hp.1.2.1⟩
    exact card_ordered_pairs M ▸ Finset.card_le_card hsub
  have hkill_ge : C_non.card + (Finset.Icc 1 N).sum (fun d => (PB_of_d d).card) ≤
      Kill_alive.card + M.card.choose 2 := by
    calc C_non.card + (Finset.Icc 1 N).sum (fun d => (PB_of_d d).card)
        = W_C.card + ((Finset.Icc 1 N).biUnion PB_of_d).card := by
            rw [hW_C_card, Finset.card_biUnion hPB_disj]
      _ = (W_C ∪ (Finset.Icc 1 N).biUnion PB_of_d).card :=
            (Finset.card_union_of_disjoint hWC_disj).symm
      _ ≤ (Kill_alive ∪ BadM).card := Finset.card_le_card hall_sub
      _ ≤ Kill_alive.card + BadM.card := Finset.card_union_le _ _
      _ ≤ Kill_alive.card + M.card.choose 2 := by omega
  have hP_sum_le : P_ap.card ≤
      (Finset.Icc 1 N).sum (fun d => (PB_of_d d).card) + D_active.card := by
    have h1 : P_ap.card ≤ (Finset.Icc 1 N).sum (fun d => (P_of_d d).card) :=
      le_trans (Finset.card_le_card hP_cover) Finset.card_biUnion_le
    have h2 : ∀ d ∈ Finset.Icc 1 N,
        (P_of_d d).card ≤ (PB_of_d d).card + (if d ∈ D_active then 1 else 0) := by
      intro d hd
      have hSd3 : ∀ q ∈ S_of_d d, 3 ≤ q.1 + q.2 := fun q hq => (Finset.mem_filter.mp hq).2.1
      have hst := staircase_defect_one (S_of_d d) hSd3
      rw [(hPB_props d hd).1] at hst
      have hPd := hPd_le_Sd d hd
      have himp : (∃ q ∈ S_of_d d, 2 ≤ q.1 ∧ 2 ≤ q.2) → d ∈ D_active := by
        rintro ⟨q, hqS, hq1, hq2⟩
        simp only [S_of_d, mem_filter] at hqS
        have hP_in_Pd := hqS.2.2.2
        have hP_in_Pap := (Finset.mem_filter.mp hP_in_Pd).1
        simp only [P_ap, mem_filter] at hP_in_Pap
        let P := (Finset.Icc (-(q.1 : ℤ)) (q.2 : ℤ)).image (fun t => ((u : ℤ) + t * (d : ℤ)).toNat)
        have h2du : 2 * d ≤ u := by nlinarith [hqS.2.2.1]
        have hPsub : P ⊆ Finset.range N := hF.1 P (Finset.mem_filter.mp hP_in_Pap.1).1
        have hnb : nbhd4 u d ⊆ P := by
          intro x hx
          simp only [nbhd4, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨-2, by simp only [mem_Icc]; omega, by omega⟩
          · exact Finset.mem_image.mpr ⟨-1, by simp only [mem_Icc]; omega, by omega⟩
          · exact Finset.mem_image.mpr ⟨1, by simp only [mem_Icc]; omega, by omega⟩
          · exact Finset.mem_image.mpr ⟨2, by simp only [mem_Icc]; omega, by omega⟩
        have hu2dN : u + 2 * d < N :=
          Finset.mem_range.mp (hPsub (hnb (by simp [nbhd4])))
        exact Finset.mem_filter.mpr ⟨hd, h2du, hu2dN, P, hP_in_Pap.1, hP_in_Pap.2.2, hP_in_Pap.2.1, hnb⟩
      split_ifs at hst with h22
      · rw [if_pos (himp h22)]; omega
      · omega
    have hsum := Finset.sum_le_sum h2
    rw [Finset.sum_add_distrib] at hsum
    have hDsum : (Finset.Icc 1 N).sum (fun d => if d ∈ D_active then 1 else 0) = D_active.card := by
      rw [← Finset.card_filter]
      congr 1
      ext d
      simp only [D_active, mem_filter]
      tauto
    rw [hDsum] at hsum
    omega
  omega

/-! ## Section 6: Main All-N Unbounded-Size Theorems -/

/-- **Theorem 1 (Exact Starred Bound — Szabó's Bound for All Starred Families, All N, Unbounded Sizes)**:
For any well-intersecting family `F` on `Finset.range N` and any `u < N`:
`|(starFamily F u)| ≤ N.choose 2 + 1 + min u (N - 1 - u) / 2`. -/
theorem exact_starred_bound {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : WellIntersecting N F) (hu : u < N) :
    (starFamily F u).card ≤ N.choose 2 + 1 + min u (N - 1 - u) / 2 := by
  have hmaster := master_starred_counting hF hu ∅ (Finset.empty_subset _)
    (fun _ hm => False.elim (by simp at hm))
    (fun _ hm1 => False.elim (by simp at hm1))
  dsimp only at hmaster
  let D_active := (Finset.Icc 1 N).filter (fun d =>
    2 * d ≤ u ∧ u + 2 * d < N ∧
    ∃ P ∈ starFamily F u, IsNonemptyAP P ∧ 4 ≤ P.card ∧ nbhd4 u d ⊆ P)
  have hD_le : D_active.card ≤ min u (N - 1 - u) / 2 := by
    have hsub : D_active ⊆ Finset.Icc 1 (min u (N - 1 - u) / 2) := by
      intro d hd
      simp only [D_active, mem_filter, mem_Icc] at hd ⊢
      omega
    calc D_active.card ≤ (Finset.Icc 1 (min u (N - 1 - u) / 2)).card := Finset.card_le_card hsub
      _ = min u (N - 1 - u) / 2 := by rw [Nat.card_Icc]; omega
  have hsing : (if ({u} : Finset ℕ) ∈ starFamily F u then 1 else 0) ≤ 1 := by split_ifs <;> omega
  simp only [Finset.card_empty, add_zero] at hmaster
  omega

/-- Corollary: `|starFamily F u| ≤ N.choose 2 + 1 + (N - 1) / 4` for all `N` and `u < N`. -/
theorem exact_starred_bound_szabo {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : WellIntersecting N F) (hu : u < N) :
    (starFamily F u).card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
  have h := exact_starred_bound hF hu
  have hmin : min u (N - 1 - u) / 2 ≤ (N - 1) / 4 := by omega
  omega

/-- **Theorem 2 (Quantitative M-Loss One-Miss Starred Bound, All N, Unbounded Sizes)**:
If `B ∈ missFamily F u` (so `u ∉ B`) and `k = N - 1 - B.card`, then
`|starFamily F u| + k ≤ N.choose 2 + min k (min u (N - 1 - u) / 2)`. -/
theorem onemiss_starred_bound_sharp {N u : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : WellIntersecting N F) (hu : u < N) (hB : B ∈ missFamily F u) :
    (starFamily F u).card + (N - 1 - B.card) ≤
      N.choose 2 + min (N - 1 - B.card) (min u (N - 1 - u) / 2) := by
  have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
  have huB : u ∉ B := (Finset.mem_filter.mp hB).2
  have hBsub : B ⊆ (Finset.range N).erase u := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => huB (h ▸ hx), hF.1 B hBF hx⟩
  let M := ((Finset.range N).erase u) \ B
  have hMsub : M ⊆ (Finset.range N).erase u := Finset.sdiff_subset
  have hMcard : M.card = N - 1 - B.card := by
    rw [Finset.card_sdiff hBsub, Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
  have hno1 : ({u} : Finset ℕ) ∉ starFamily F u := by
    intro h1
    have hne : ({u} : Finset ℕ) ≠ B := fun heq => huB (heq ▸ Finset.mem_singleton_self u)
    rcases hF.2 {u} (Finset.mem_filter.mp h1).1 B hBF hne with ⟨a, _, _, _, hk, hAP⟩
    have hmem : a ∈ ({u} : Finset ℕ) ∩ B := by
      rw [hAP]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
    have ha1 := (Finset.mem_inter.mp hmem).1
    have ha2 := (Finset.mem_inter.mp hmem).2
    simp at ha1; subst ha1; exact huB ha2
  have hno2 : ∀ m ∈ M, ({u, m} : Finset ℕ) ∉ starFamily F u := by
    intro m hm h2
    have hmB : m ∉ B := (Finset.mem_sdiff.mp hm).2
    have hne : ({u, m} : Finset ℕ) ≠ B := fun heq => huB (heq ▸ by simp)
    rcases hF.2 {u, m} (Finset.mem_filter.mp h2).1 B hBF hne with ⟨a, _, _, _, hk, hAP⟩
    have hmem : a ∈ ({u, m} : Finset ℕ) ∩ B := by
      rw [hAP]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
    have ha1 := (Finset.mem_inter.mp hmem).1
    have ha2 := (Finset.mem_inter.mp hmem).2
    simp only [mem_insert, mem_singleton] at ha1
    rcases ha1 with rfl | rfl
    · exact huB ha2
    · exact hmB ha2
  have hno3 : ∀ m1 ∈ M, ∀ m2 ∈ M, m1 < m2 → ({u, m1, m2} : Finset ℕ) ∉ starFamily F u := by
    intro m1 hm1 m2 hm2 _ h3
    have hm1B : m1 ∉ B := (Finset.mem_sdiff.mp hm1).2
    have hm2B : m2 ∉ B := (Finset.mem_sdiff.mp hm2).2
    have hne : ({u, m1, m2} : Finset ℕ) ≠ B := fun heq => huB (heq ▸ by simp)
    rcases hF.2 {u, m1, m2} (Finset.mem_filter.mp h3).1 B hBF hne with ⟨a, _, _, _, hk, hAP⟩
    have hmem : a ∈ ({u, m1, m2} : Finset ℕ) ∩ B := by
      rw [hAP]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
    have ha1 := (Finset.mem_inter.mp hmem).1
    have ha2 := (Finset.mem_inter.mp hmem).2
    simp only [mem_insert, mem_singleton] at ha1
    rcases ha1 with rfl | rfl | rfl
    · exact huB ha2
    · exact hm1B ha2
    · exact hm2B ha2
  have hmaster := master_starred_counting hF hu M hMsub hno2 hno3
  dsimp only at hmaster
  rw [if_neg hno1, add_zero, hMcard] at hmaster
  let D_active := (Finset.Icc 1 N).filter (fun d =>
    2 * d ≤ u ∧ u + 2 * d < N ∧
    ∃ P ∈ starFamily F u, IsNonemptyAP P ∧ 4 ≤ P.card ∧ nbhd4 u d ⊆ P)
  have hD_le_mid : D_active.card ≤ min u (N - 1 - u) / 2 := by
    have hsub : D_active ⊆ Finset.Icc 1 (min u (N - 1 - u) / 2) := by
      intro d hd; simp only [D_active, mem_filter, mem_Icc] at hd ⊢; omega
    calc D_active.card ≤ (Finset.Icc 1 (min u (N - 1 - u) / 2)).card := Finset.card_le_card hsub
      _ = min u (N - 1 - u) / 2 := by rw [Nat.card_Icc]; omega
  have hD_le_M : D_active.card ≤ M.card := by
    apply double_count_D_le_M M D_active
    intro d hd
    simp only [D_active, mem_filter, mem_Icc] at hd
    rcases hd with ⟨⟨hd1, _⟩, h2du, hu2dN, P, hPFu, _, _, hnb⟩
    have hne : P ≠ B := fun heq => huB (heq ▸ (Finset.mem_filter.mp hPFu).2)
    have hAP := hF.2 P (Finset.mem_filter.mp hPFu).1 B hBF hne
    exact ⟨hd1, h2du, centered_five_hits_M_twice hd1 h2du hu2dN hnb huB hAP⟩
  rw [hMcard] at hD_le_M
  have hD_min : D_active.card ≤ min (N - 1 - B.card) (min u (N - 1 - u) / 2) :=
    le_min hD_le_M hD_le_mid
  omega

/-- **Theorem 3 (THE ONE-MISS STARRED BOUND — All N, Unbounded Set Sizes)**:
If `F` is a well-intersecting family on `Finset.range N`, `u < N`, and there exists
at least one member `B ∈ F` with `u ∉ B` (arbitrary size `|B|`), then
`|(starFamily F u)| ≤ N.choose 2`. -/
theorem onemiss_starred_bound {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : WellIntersecting N F) (hu : u < N) (hmiss : (missFamily F u).Nonempty) :
    (starFamily F u).card ≤ N.choose 2 := by
  rcases hmiss with ⟨B, hB⟩
  have h := onemiss_starred_bound_sharp hF hu hB
  have hmin : min (N - 1 - B.card) (min u (N - 1 - u) / 2) ≤ N - 1 - B.card := min_le_left _ _
  omega

/-- **Theorem 4 (All-N Near-Starred Closure, Unbounded Set Sizes)**:
If `F` is a well-intersecting family on `Finset.range N` and there exists `u < N`
missed by at least `1` and at most `1 + (N - 1) / 4` members of `F`, then
`F.card ≤ N.choose 2 + 1 + (N - 1) / 4`. -/
theorem near_starred_closure {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : WellIntersecting N F) (hu : u < N)
    (hmiss_pos : 1 ≤ (missFamily F u).card)
    (hmiss_le : (missFamily F u).card ≤ 1 + (N - 1) / 4) :
    F.card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
  have hne : (missFamily F u).Nonempty := Finset.card_pos.mp (by omega)
  have hstar := onemiss_starred_bound hF hu hne
  have hpart := card_star_add_miss F u
  omega

/-- **Theorem 5 (All-N Single-Miss Closure, Unbounded Set Sizes)**:
If `F` is a well-intersecting family on `Finset.range N` and some `u < N` is missed by
exactly one member of `F`, then `F.card ≤ N.choose 2 + 1`. -/
theorem single_miss_closure {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : WellIntersecting N F) (hu : u < N) (hmiss1 : (missFamily F u).card = 1) :
    F.card ≤ N.choose 2 + 1 := by
  have hne : (missFamily F u).Nonempty := Finset.card_pos.mp (by omega)
  have hstar := onemiss_starred_bound hF hu hne
  have hpart := card_star_add_miss F u
  omega

end Erdos272OneMissW13

#print axioms Erdos272OneMissW13.four_mul_Phi_ge
#print axioms Erdos272OneMissW13.staircase_defect_one
#print axioms Erdos272OneMissW13.private_bad_pair
#print axioms Erdos272OneMissW13.exact_starred_bound
#print axioms Erdos272OneMissW13.exact_starred_bound_szabo
#print axioms Erdos272OneMissW13.onemiss_starred_bound_sharp
#print axioms Erdos272OneMissW13.onemiss_starred_bound
#print axioms Erdos272OneMissW13.near_starred_closure
#print axioms Erdos272OneMissW13.single_miss_closure
