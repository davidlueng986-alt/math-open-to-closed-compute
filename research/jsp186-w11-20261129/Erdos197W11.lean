/-!
# Wave 11 Attack on Erdős Problem #197 (`JSP-000186`)

**Problem Statement (Erdős #197 / Davis–Entringer–Graham–Simmons 1977):**
Can `ℕ` be partitioned into two sets `A, B`, each of which admits an `ω`-permutation
avoiding monotone 3-term arithmetic progressions?

**Status as of November 29, 2026:** OPEN.
Recent 2026 literature:
- J. Geneson (`arXiv:2608.12604`, Aug 12, 2026): proved `α_ℕ(3) ≥ 2/3` using ratio-4
  doubling blocks with growing bottom slivers excised.
- W. Kasel (`arXiv:2609.02939`, Aug 31, 2026): proved the canonical dyadic set
  `S_A = ⋃_{k ≥ 1} (2^{2k-1}, 2^{2k}]` is not 3-permutable via the 3-axiom order gadget
  `C3` on `(M, 2M]` for `M ≡ 0 (mod 8)`.

**Theorems Formalized Here (Zero `sorry`, Pure Lean 4.36.0 Core, Standard Axioms Only):**
1. `c3_core_unsat`: Complete Lean 4 formalization of the `C3` Core Theorem for all
   `M ≥ 16` with `M ≡ 0 (mod 8)`, via abstract zigzag ladders, phase dichotomy, and
   phase-blind mirror-flood induction (`L1` + `FLIP`).
2. `all_residues_universal_attack` (**NEW**): For EVERY integer `L ≥ 30` (all 8 residues
   mod 8) and EVERY `D₁ ≥ 29` with `L ≥ D₁ + 1`, no 3-AP-free linear order of `{1, …, L}`
   satisfies the 3 shifted attack axioms induced by `{D₁, D₁ + 1}`.
3. `universal_almost_doubling_obstruction` (**NEW**): No 3-permutable set `S ⊆ ℕ` contains
   infinitely many intervals `(A, B]` with `A → ∞`, `B - A → ∞`, and bounded additive
   deficit `2 * A ≤ B + C`. In particular, Geneson's growing bottom-sliver excision is
   strictly necessary for any ratio-2 block construction.
4. `canonical_dyadic_not_3permutable`: Kasel's Main Theorem (Theorem 21) as a short
   corollary of `universal_almost_doubling_obstruction`.
5. `alternating_interval_partition_obstruction` (**NEW**): No 2-partition of `ℕ` into
   alternating intervals `(u_k, u_{k+1}]` with `u_k → ∞`, `u_{k+1} - u_k → ∞`, and
   `2 * u_k ≤ u_{k+1} + C` infinitely often can solve Erdős #197.
6. `orbit_obstruction` and `ray_piercing`: General orbit obstruction for bounded-position
   reflectors and ray piercing for any 2-partition of `ℕ` into 3-permutable sets.
-/

namespace Erdos197W11

/-! ## Section 1: Core Definitions -/

/-- A sequence `f : Nat → Nat` contains a monotone 3-term arithmetic progression. -/
def HasMonotone3AP (f : Nat → Nat) : Prop :=
  ∃ i j k : Nat, i < j ∧ j < k ∧
    ((f i < f j ∧ f j < f k ∧ f i + f k = 2 * f j) ∨
     (f k < f j ∧ f j < f i ∧ f i + f k = 2 * f j))

/-- A subset `S : Nat → Prop` is 3-permutable if it admits an `ω`-permutation
avoiding monotone 3-term arithmetic progressions. -/
def Is3Permutable (S : Nat → Prop) : Prop :=
  ∃ π : Nat → Nat,
    (∀ i j, π i = π j → i = j) ∧
    (∀ n, S (π n)) ∧
    (∀ x, S x → ∃ n, π n = x) ∧
    ¬ HasMonotone3AP π

/-- A strict linear order on `{1, …, M}` avoiding monotone 3-term arithmetic progressions. -/
structure APFreeOrder (M : Nat) where
  lt : Nat → Nat → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, a ≠ b → lt a b ∨ lt b a
  ap_free : ∀ a b c, 1 ≤ a → c ≤ M → a < b → a + c = 2 * b → (lt a b ↔ lt c b)

theorem APFreeOrder.asym {M : Nat} (O : APFreeOrder M) {a b : Nat}
    (hab : O.lt a b) (hba : O.lt b a) : False :=
  O.irrefl a (O.trans a b a hab hba)

theorem APFreeOrder.lt_iff_not_gt {M : Nat} (O : APFreeOrder M) {a b : Nat}
    (hne : a ≠ b) : O.lt a b ↔ ¬ O.lt b a := by
  constructor
  · intro hab hba
    exact O.asym hab hba
  · intro hnot
    cases O.total a b hne with
    | inl h => exact h
    | inr h => exact False.elim (hnot h)

theorem APFreeOrder.mirror_in {M : Nat} (O : APFreeOrder M) {a b c : Nat}
    (ha : 1 ≤ a) (haM : a ≤ M) (hc : 1 ≤ c) (hcM : c ≤ M)
    (hne : a ≠ b) (hsum : a + c = 2 * b) :
    O.lt a b ↔ O.lt c b := by
  have hcases : a < b ∨ b < a := by omega
  cases hcases with
  | inl hlt =>
    exact O.ap_free a b c ha hcM hlt hsum
  | inr hgt =>
    have hlt' : c < b := by omega
    have hsum' : c + a = 2 * b := by omega
    exact (O.ap_free c b a hc haM hlt' hsum').symm

theorem APFreeOrder.mirror_out {M : Nat} (O : APFreeOrder M) {a b c : Nat}
    (ha : 1 ≤ a) (haM : a ≤ M) (hc : 1 ≤ c) (hcM : c ≤ M)
    (hne : a ≠ b) (hsum : a + c = 2 * b) :
    O.lt b a ↔ O.lt b c := by
  have h1 := O.lt_iff_not_gt (a := b) (b := a) (by omega)
  have h2 := O.lt_iff_not_gt (a := b) (b := c) (by omega)
  have hm := O.mirror_in ha haM hc hcM hne hsum
  constructor
  · intro hba
    apply h2.mpr
    intro hcb
    exact (h1.mp hba) (hm.mpr hcb)
  · intro hbc
    apply h1.mpr
    intro hab
    exact (h2.mp hbc) (hm.mp hab)

/-! ## Section 2: Abstract Ladder Toolkit (Zigzag, Phase Dichotomy, Mirror-Flood) -/

/-- Even-indexed rungs lead their neighbors along `w 0, …, w N`. -/
def EvenLeads {M : Nat} (O : APFreeOrder M) (w : Nat → Nat) (N : Nat) : Prop :=
  ∀ i, i + 1 ≤ N →
    (i % 2 = 0 → O.lt (w i) (w (i + 1))) ∧
    (i % 2 = 1 → O.lt (w (i + 1)) (w i))

/-- Odd-indexed rungs lead their neighbors along `w 0, …, w N`. -/
def OddLeads {M : Nat} (O : APFreeOrder M) (w : Nat → Nat) (N : Nat) : Prop :=
  ∀ i, i + 1 ≤ N →
    (i % 2 = 0 → O.lt (w (i + 1)) (w i)) ∧
    (i % 2 = 1 → O.lt (w i) (w (i + 1)))

theorem zigzag_even {M : Nat} (O : APFreeOrder M) (w : Nat → Nat) (N : Nat)
    (hstep : ∀ i, i + 2 ≤ N →
      1 ≤ w i ∧ w (i + 2) ≤ M ∧ w i < w (i + 1) ∧ w i + w (i + 2) = 2 * w (i + 1))
    (hseed : O.lt (w 0) (w 1)) :
    EvenLeads O w N := by
  intro i
  induction i with
  | zero =>
    intro _
    constructor
    · intro _; exact hseed
    · intro h; omega
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hs := hstep k (by omega)
    have h1 : 1 ≤ w k := hs.1
    have h2 : w (k + 2) ≤ M := hs.2.1
    have h3 : w k < w (k + 1) := hs.2.2.1
    have h4 : w k + w (k + 2) = 2 * w (k + 1) := hs.2.2.2
    have hwkM : w k ≤ M := by omega
    have hwk2 : 1 ≤ w (k + 2) := by omega
    constructor
    · intro heven
      have hkodd : k % 2 = 1 := by omega
      have hlt : O.lt (w (k + 1)) (w k) := hprev.2 hkodd
      exact (O.mirror_out h1 hwkM hwk2 h2 (by omega) h4).mp hlt
    · intro hodd
      have hkeven : k % 2 = 0 := by omega
      have hlt : O.lt (w k) (w (k + 1)) := hprev.1 hkeven
      exact (O.mirror_in h1 hwkM hwk2 h2 (by omega) h4).mp hlt

theorem zigzag_odd {M : Nat} (O : APFreeOrder M) (w : Nat → Nat) (N : Nat)
    (hstep : ∀ i, i + 2 ≤ N →
      1 ≤ w i ∧ w (i + 2) ≤ M ∧ w i < w (i + 1) ∧ w i + w (i + 2) = 2 * w (i + 1))
    (hseed : O.lt (w 1) (w 0)) :
    OddLeads O w N := by
  intro i
  induction i with
  | zero =>
    intro _
    constructor
    · intro _; exact hseed
    · intro h; omega
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hs := hstep k (by omega)
    have h1 : 1 ≤ w k := hs.1
    have h2 : w (k + 2) ≤ M := hs.2.1
    have h3 : w k < w (k + 1) := hs.2.2.1
    have h4 : w k + w (k + 2) = 2 * w (k + 1) := hs.2.2.2
    have hwkM : w k ≤ M := by omega
    have hwk2 : 1 ≤ w (k + 2) := by omega
    constructor
    · intro heven
      have hkodd : k % 2 = 1 := by omega
      have hlt : O.lt (w k) (w (k + 1)) := hprev.2 hkodd
      exact (O.mirror_in h1 hwkM hwk2 h2 (by omega) h4).mp hlt
    · intro hodd
      have hkeven : k % 2 = 0 := by omega
      have hlt : O.lt (w (k + 1)) (w k) := hprev.1 hkeven
      exact (O.mirror_out h1 hwkM hwk2 h2 (by omega) h4).mp hlt

theorem phase_dichotomy {M : Nat} (O : APFreeOrder M) (w : Nat → Nat) (N : Nat)
    (hstep : ∀ i, i + 2 ≤ N →
      1 ≤ w i ∧ w (i + 2) ≤ M ∧ w i < w (i + 1) ∧ w i + w (i + 2) = 2 * w (i + 1))
    (hne01 : w 0 ≠ w 1) :
    EvenLeads O w N ∨ OddLeads O w N := by
  cases O.total (w 0) (w 1) hne01 with
  | inl h => exact Or.inl (zigzag_even O w N hstep h)
  | inr h => exact Or.inr (zigzag_odd O w N hstep h)

/-- Symmetric propagation on `{0, …, K}`: if `P` is mirror-symmetric and propagates
upward (`i → i + 1`), then a single seed `P i₀` floods the entire interval. -/
theorem interval_prop_all (K : Nat) (P : Nat → Prop)
    (hsym : ∀ i, i ≤ K → P i → P (K - i))
    (hup : ∀ i, i < K → P i → P (i + 1))
    (i0 : Nat) (hi0 : i0 ≤ K) (h0 : P i0) :
    ∀ i, i ≤ K → P i := by
  have hwalk : ∀ d j, j + d ≤ K → P j → P (j + d) := by
    intro d
    induction d with
    | zero =>
      intro j _ hj
      exact hj
    | succ d ih =>
      intro j hjd hj
      have hprev : P (j + d) := ih j (by omega) hj
      exact hup (j + d) (by omega) hprev
  intro i hi
  have hcases : i0 ≤ i ∨ i < i0 := by omega
  cases hcases with
  | inl hle =>
    have h1 := hwalk (i - i0) i0 (by omega) h0
    have heq : i0 + (i - i0) = i := by omega
    rw [heq] at h1
    exact h1
  | inr hgt =>
    have h0' : P (K - i0) := hsym i0 hi0 h0
    have h1 := hwalk ((K - i) - (K - i0)) (K - i0) (by omega) h0'
    have heq1 : (K - i0) + ((K - i) - (K - i0)) = K - i := by omega
    rw [heq1] at h1
    have h2 : P (K - (K - i)) := hsym (K - i) (by omega) h1
    have heq2 : K - (K - i) = i := by omega
    rw [heq2] at h2
    exact h2

/-- Phase-blind outward mirror-flood: if `c ≺ w i₀` for some `i₀ ≤ K` (with `K` odd),
then `c ≺ w i` for every `i ≤ K`. -/
theorem flood_outward {M : Nat} (O : APFreeOrder M) (w : Nat → Nat) (c K : Nat)
    (hK_odd : K % 2 = 1)
    (hstep : ∀ i, i + 2 ≤ K →
      1 ≤ w i ∧ w (i + 2) ≤ M ∧ w i < w (i + 1) ∧ w i + w (i + 2) = 2 * w (i + 1))
    (hne01 : w 0 ≠ w 1)
    (hmirror : ∀ i, i ≤ K → 1 ≤ w i ∧ w i ≤ M ∧ w i + w (K - i) = 2 * c ∧ w i ≠ c)
    (i0 : Nat) (hi0 : i0 ≤ K) (hseed : O.lt c (w i0)) :
    ∀ i, i ≤ K → O.lt c (w i) := by
  have hsym : ∀ i, i ≤ K → O.lt c (w i) → O.lt c (w (K - i)) := by
    intro i hi hlt
    have hm1 := hmirror i hi
    have hm2 := hmirror (K - i) (by omega)
    exact (O.mirror_out hm1.1 hm1.2.1 hm2.1 hm2.2.1 hm1.2.2.2 hm1.2.2.1).mp hlt
  cases phase_dichotomy O w K hstep hne01 with
  | inl heven =>
    apply interval_prop_all K (fun i => O.lt c (w i)) hsym _ i0 hi0 hseed
    intro i hi hci
    have hpar_cases : i % 2 = 0 ∨ i % 2 = 1 := by omega
    cases hpar_cases with
    | inl hpar =>
      have hlead : O.lt (w i) (w (i + 1)) := (heven i (by omega)).1 hpar
      exact O.trans c (w i) (w (i + 1)) hci hlead
    | inr hpar =>
      have hmir : O.lt c (w (K - i)) := hsym i (by omega) hci
      have hpar' : (K - i - 1) % 2 = 1 := by omega
      have hlead : O.lt (w (K - i - 1 + 1)) (w (K - i - 1)) := (heven (K - i - 1) (by omega)).2 hpar'
      have heq1 : K - i - 1 + 1 = K - i := by omega
      have heq2 : K - i - 1 = K - (i + 1) := by omega
      rw [heq1, heq2] at hlead
      have hcnext : O.lt c (w (K - (i + 1))) := O.trans c (w (K - i)) (w (K - (i + 1))) hmir hlead
      have hback := hsym (K - (i + 1)) (by omega) hcnext
      have heq3 : K - (K - (i + 1)) = i + 1 := by omega
      rw [heq3] at hback
      exact hback
  | inr hodd =>
    apply interval_prop_all K (fun i => O.lt c (w i)) hsym _ i0 hi0 hseed
    intro i hi hci
    have hpar_cases : i % 2 = 0 ∨ i % 2 = 1 := by omega
    cases hpar_cases with
    | inl hpar =>
      have hmir : O.lt c (w (K - i)) := hsym i (by omega) hci
      have hpar' : (K - i - 1) % 2 = 0 := by omega
      have hlead : O.lt (w (K - i - 1 + 1)) (w (K - i - 1)) := (hodd (K - i - 1) (by omega)).1 hpar'
      have heq1 : K - i - 1 + 1 = K - i := by omega
      have heq2 : K - i - 1 = K - (i + 1) := by omega
      rw [heq1, heq2] at hlead
      have hcnext : O.lt c (w (K - (i + 1))) := O.trans c (w (K - i)) (w (K - (i + 1))) hmir hlead
      have hback := hsym (K - (i + 1)) (by omega) hcnext
      have heq3 : K - (K - (i + 1)) = i + 1 := by omega
      rw [heq3] at hback
      exact hback
    | inr hpar =>
      have hlead : O.lt (w i) (w (i + 1)) := (hodd i (by omega)).2 hpar
      exact O.trans c (w i) (w (i + 1)) hci hlead

/-- Phase-blind inward mirror-flood: if `w i₀ ≺ c` for some `i₀ ≤ K` (with `K` odd),
then `w i ≺ c` for every `i ≤ K`. -/
theorem flood_inward {M : Nat} (O : APFreeOrder M) (w : Nat → Nat) (c K : Nat)
    (hK_odd : K % 2 = 1)
    (hstep : ∀ i, i + 2 ≤ K →
      1 ≤ w i ∧ w (i + 2) ≤ M ∧ w i < w (i + 1) ∧ w i + w (i + 2) = 2 * w (i + 1))
    (hne01 : w 0 ≠ w 1)
    (hmirror : ∀ i, i ≤ K → 1 ≤ w i ∧ w i ≤ M ∧ w i + w (K - i) = 2 * c ∧ w i ≠ c)
    (i0 : Nat) (hi0 : i0 ≤ K) (hseed : O.lt (w i0) c) :
    ∀ i, i ≤ K → O.lt (w i) c := by
  have hsym : ∀ i, i ≤ K → O.lt (w i) c → O.lt (w (K - i)) c := by
    intro i hi hlt
    have hm1 := hmirror i hi
    have hm2 := hmirror (K - i) (by omega)
    exact (O.mirror_in hm1.1 hm1.2.1 hm2.1 hm2.2.1 hm1.2.2.2 hm1.2.2.1).mp hlt
  cases phase_dichotomy O w K hstep hne01 with
  | inl heven =>
    apply interval_prop_all K (fun i => O.lt (w i) c) hsym _ i0 hi0 hseed
    intro i hi hic
    have hpar_cases : i % 2 = 0 ∨ i % 2 = 1 := by omega
    cases hpar_cases with
    | inl hpar =>
      have hmir : O.lt (w (K - i)) c := hsym i (by omega) hic
      have hpar' : (K - i - 1) % 2 = 0 := by omega
      have hlead : O.lt (w (K - i - 1)) (w (K - i - 1 + 1)) := (heven (K - i - 1) (by omega)).1 hpar'
      have heq1 : K - i - 1 + 1 = K - i := by omega
      have heq2 : K - i - 1 = K - (i + 1) := by omega
      rw [heq1, heq2] at hlead
      have hcnext : O.lt (w (K - (i + 1))) c := O.trans (w (K - (i + 1))) (w (K - i)) c hlead hmir
      have hback := hsym (K - (i + 1)) (by omega) hcnext
      have heq3 : K - (K - (i + 1)) = i + 1 := by omega
      rw [heq3] at hback
      exact hback
    | inr hpar =>
      have hlead : O.lt (w (i + 1)) (w i) := (heven i (by omega)).2 hpar
      exact O.trans (w (i + 1)) (w i) c hlead hic
  | inr hodd =>
    apply interval_prop_all K (fun i => O.lt (w i) c) hsym _ i0 hi0 hseed
    intro i hi hic
    have hpar_cases : i % 2 = 0 ∨ i % 2 = 1 := by omega
    cases hpar_cases with
    | inl hpar =>
      have hlead : O.lt (w (i + 1)) (w i) := (hodd i (by omega)).1 hpar
      exact O.trans (w (i + 1)) (w i) c hlead hic
    | inr hpar =>
      have hmir : O.lt (w (K - i)) c := hsym i (by omega) hic
      have hpar' : (K - i - 1) % 2 = 1 := by omega
      have hlead : O.lt (w (K - i - 1)) (w (K - i - 1 + 1)) := (hodd (K - i - 1) (by omega)).2 hpar'
      have heq1 : K - i - 1 + 1 = K - i := by omega
      have heq2 : K - i - 1 = K - (i + 1) := by omega
      rw [heq1, heq2] at hlead
      have hcnext : O.lt (w (K - (i + 1))) c := O.trans (w (K - (i + 1))) (w (K - i)) c hlead hmir
      have hback := hsym (K - (i + 1)) (by omega) hcnext
      have heq3 : K - (K - (i + 1)) = i + 1 := by omega
      rw [heq3] at hback
      exact hback

/-! ## Section 3: The C3 Core Theorem (`M ≡ 0 mod 8`, `M ≥ 16`) -/

/-- Layer 1 (`L1`): For `M ≡ 0 (mod 8)` with `M ≥ 16`, axioms `A2: M - 3 ≺ 6` and
`A3: M - 10 ≺ 3` force `5 ≺ 3`. -/
theorem c3_layer1 {M : Nat} (O : APFreeOrder M)
    (hM8 : M % 8 = 0) (hM16 : 16 ≤ M)
    (hA2 : O.lt (M - 3) 6) (hA3 : O.lt (M - 10) 3) :
    O.lt 5 3 := by
  let m0 := M / 2
  cases O.total 5 3 (by omega) with
  | inl h53 => exact h53
  | inr h35 =>
    exfalso
    have hstep_odd : ∀ i, i + 2 ≤ m0 - 1 →
        1 ≤ 1 + 2 * i ∧ 1 + 2 * (i + 2) ≤ M ∧
        1 + 2 * i < 1 + 2 * (i + 1) ∧
        (1 + 2 * i) + (1 + 2 * (i + 2)) = 2 * (1 + 2 * (i + 1)) := by
      intro i hi; omega
    have hodd_leads : OddLeads O (fun i => 1 + 2 * i) (m0 - 1) := by
      cases phase_dichotomy O (fun i => 1 + 2 * i) (m0 - 1) hstep_odd (by omega) with
      | inl hev =>
        have hbad : O.lt (1 + 2 * (1 + 1)) (1 + 2 * 1) := (hev 1 (by omega)).2 (by omega)
        exact False.elim (O.asym h35 hbad)
      | inr hod => exact hod
    cases O.total (M - 5) m0 (by omega) with
    | inl hpolar_seed =>
      -- Case I: M - 5 ≺ m0
      have hpolar : ∀ i, i ≤ m0 - 1 → O.lt (1 + 2 * i) m0 :=
        flood_inward O (fun i => 1 + 2 * i) m0 (m0 - 1) (by omega) hstep_odd (by omega)
          (by intro i hi; omega) (m0 - 3) (by omega)
          (by have : 1 + 2 * (m0 - 3) = M - 5 := by omega; rw [this]; exact hpolar_seed)
      have hcstar_m0 : O.lt (m0 + 1) m0 := by
        have h := hpolar (m0 / 2) (by omega)
        have heq : 1 + 2 * (m0 / 2) = m0 + 1 := by omega
        rw [heq] at h; exact h
      have hseed_g4 : O.lt (m0 - 1) (m0 + 1) := by
        have h := (hodd_leads (m0 / 2 - 1) (by omega)).2 (by omega)
        have heq1 : 1 + 2 * (m0 / 2 - 1) = m0 - 1 := by omega
        have heq2 : 1 + 2 * (m0 / 2 - 1 + 1) = m0 + 1 := by omega
        rw [heq1, heq2] at h; exact h
      have hg4 : ∀ i, i ≤ M / 4 - 1 → O.lt (3 + 4 * i) (m0 + 1) :=
        flood_inward O (fun i => 3 + 4 * i) (m0 + 1) (M / 4 - 1) (by omega)
          (by intro i hi; omega) (by omega) (by intro i hi; omega)
          (M / 8 - 1) (by omega)
          (by have : 3 + 4 * (M / 8 - 1) = m0 - 1 := by omega; rw [this]; exact hseed_g4)
      have h3_cstar : O.lt 3 (m0 + 1) := hg4 0 (by omega)
      have hp2 : ∀ i, i ≤ m0 - 1 → O.lt (m0 + 1) (2 + 2 * i) :=
        flood_outward O (fun i => 2 + 2 * i) (m0 + 1) (m0 - 1) (by omega)
          (by intro i hi; omega) (by omega) (by intro i hi; omega)
          (m0 / 2 - 1) (by omega)
          (by have : 2 + 2 * (m0 / 2 - 1) = m0 := by omega; rw [this]; exact hcstar_m0)
      have hcstar_t10 : O.lt (m0 + 1) (M - 10) := by
        have h := hp2 (m0 - 6) (by omega)
        have heq : 2 + 2 * (m0 - 6) = M - 10 := by omega
        rw [heq] at h; exact h
      exact O.asym (O.trans 3 (m0 + 1) (M - 10) h3_cstar hcstar_t10) hA3
    | inr hpolar_seed =>
      -- Case II: m0 ≺ M - 5
      have hpolar : ∀ i, i ≤ m0 - 1 → O.lt m0 (1 + 2 * i) :=
        flood_outward O (fun i => 1 + 2 * i) m0 (m0 - 1) (by omega) hstep_odd (by omega)
          (by intro i hi; omega) (m0 - 3) (by omega)
          (by have : 1 + 2 * (m0 - 3) = M - 5 := by omega; rw [this]; exact hpolar_seed)
      have hm0_css : O.lt m0 (m0 - 1) := by
        have h := hpolar (m0 / 2 - 1) (by omega)
        have heq : 1 + 2 * (m0 / 2 - 1) = m0 - 1 := by omega
        rw [heq] at h; exact h
      have hseed_g4 : O.lt (m0 - 1) (m0 + 1) := by
        have h := (hodd_leads (m0 / 2 - 1) (by omega)).2 (by omega)
        have heq1 : 1 + 2 * (m0 / 2 - 1) = m0 - 1 := by omega
        have heq2 : 1 + 2 * (m0 / 2 - 1 + 1) = m0 + 1 := by omega
        rw [heq1, heq2] at h; exact h
      have hg4 : ∀ i, i ≤ M / 4 - 1 → O.lt (m0 - 1) (1 + 4 * i) :=
        flood_outward O (fun i => 1 + 4 * i) (m0 - 1) (M / 4 - 1) (by omega)
          (by intro i hi; omega) (by omega) (by intro i hi; omega)
          (M / 8) (by omega)
          (by have : 1 + 4 * (M / 8) = m0 + 1 := by omega; rw [this]; exact hseed_g4)
      have hcss_t3 : O.lt (m0 - 1) (M - 3) := by
        have h := hg4 (M / 4 - 1) (by omega)
        have heq : 1 + 4 * (M / 4 - 1) = M - 3 := by omega
        rw [heq] at h; exact h
      have hp2 : ∀ i, i ≤ m0 - 3 → O.lt (2 + 2 * i) (m0 - 1) :=
        flood_inward O (fun i => 2 + 2 * i) (m0 - 1) (m0 - 3) (by omega)
          (by intro i hi; omega) (by omega) (by intro i hi; omega)
          (m0 / 2 - 1) (by omega)
          (by have : 2 + 2 * (m0 / 2 - 1) = m0 := by omega; rw [this]; exact hm0_css)
      have h6_css : O.lt 6 (m0 - 1) := hp2 2 (by omega)
      exact O.asym (O.trans (m0 - 1) (M - 3) 6 hcss_t3 hA2) h6_css

/-- Main `C3` Core Theorem: For every `M ≡ 0 (mod 8)` with `M ≥ 16`, no 3-AP-free linear
order of `{1, …, M}` satisfies `{M - 5 ≺ 5, M - 3 ≺ 6, M - 10 ≺ 3}`. -/
theorem c3_core_unsat {M : Nat} (O : APFreeOrder M)
    (hM8 : M % 8 = 0) (hM16 : 16 ≤ M)
    (hA1 : O.lt (M - 5) 5) (hA2 : O.lt (M - 3) 6) (hA3 : O.lt (M - 10) 3) :
    False := by
  let m0 := M / 2
  have h53 : O.lt 5 3 := c3_layer1 O hM8 hM16 hA2 hA3
  have hstep_odd : ∀ i, i + 2 ≤ m0 - 1 →
      1 ≤ 1 + 2 * i ∧ 1 + 2 * (i + 2) ≤ M ∧
      1 + 2 * i < 1 + 2 * (i + 1) ∧
      (1 + 2 * i) + (1 + 2 * (i + 2)) = 2 * (1 + 2 * (i + 1)) := by
    intro i hi; omega
  have heven_leads : EvenLeads O (fun i => 1 + 2 * i) (m0 - 1) := by
    cases phase_dichotomy O (fun i => 1 + 2 * i) (m0 - 1) hstep_odd (by omega) with
    | inl hev => exact hev
    | inr hod =>
      have hbad : O.lt (1 + 2 * 1) (1 + 2 * (1 + 1)) := (hod 1 (by omega)).2 (by omega)
      exact False.elim (O.asym h53 hbad)
  have hseed_m0 : O.lt (m0 + 1) (m0 - 1) := by
    have h := (heven_leads (m0 / 2 - 1) (by omega)).2 (by omega)
    have heq1 : 1 + 2 * (m0 / 2 - 1 + 1) = m0 + 1 := by omega
    have heq2 : 1 + 2 * (m0 / 2 - 1) = m0 - 1 := by omega
    rw [heq1, heq2] at h; exact h
  cases O.total (M - 5) m0 (by omega) with
  | inl hpolar_seed =>
    -- FLIP Case I: M - 5 ≺ m0
    have hpolar : ∀ i, i ≤ m0 - 1 → O.lt (1 + 2 * i) m0 :=
      flood_inward O (fun i => 1 + 2 * i) m0 (m0 - 1) (by omega) hstep_odd (by omega)
        (by intro i hi; omega) (m0 - 3) (by omega)
        (by have : 1 + 2 * (m0 - 3) = M - 5 := by omega; rw [this]; exact hpolar_seed)
    have hcss_m0 : O.lt (m0 - 1) m0 := by
      have h := hpolar (m0 / 2 - 1) (by omega)
      have heq : 1 + 2 * (m0 / 2 - 1) = m0 - 1 := by omega
      rw [heq] at h; exact h
    have hp2 : ∀ i, i ≤ m0 - 3 → O.lt (m0 - 1) (2 + 2 * i) :=
      flood_outward O (fun i => 2 + 2 * i) (m0 - 1) (m0 - 3) (by omega)
        (by intro i hi; omega) (by omega) (by intro i hi; omega)
        (m0 / 2 - 1) (by omega)
        (by have : 2 + 2 * (m0 / 2 - 1) = m0 := by omega; rw [this]; exact hcss_m0)
    have hcss_t10 : O.lt (m0 - 1) (M - 10) := by
      have h := hp2 (m0 - 6) (by omega)
      have heq : 2 + 2 * (m0 - 6) = M - 10 := by omega
      rw [heq] at h; exact h
    have hcss_3 : O.lt (m0 - 1) 3 := O.trans (m0 - 1) (M - 10) 3 hcss_t10 hA3
    have hcss_t5 : O.lt (m0 - 1) (M - 5) :=
      (O.mirror_out (a := 3) (b := m0 - 1) (c := M - 5)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp hcss_3
    have hcss_5 : O.lt (m0 - 1) 5 := O.trans (m0 - 1) (M - 5) 5 hcss_t5 hA1
    have hg4 : ∀ i, i ≤ M / 4 - 1 → O.lt (1 + 4 * i) (m0 - 1) :=
      flood_inward O (fun i => 1 + 4 * i) (m0 - 1) (M / 4 - 1) (by omega)
        (by intro i hi; omega) (by omega) (by intro i hi; omega)
        (M / 8) (by omega)
        (by have : 1 + 4 * (M / 8) = m0 + 1 := by omega; rw [this]; exact hseed_m0)
    have h5_css : O.lt 5 (m0 - 1) := hg4 1 (by omega)
    exact O.asym hcss_5 h5_css
  | inr hpolar_seed =>
    -- FLIP Case II: m0 ≺ M - 5
    have hpolar : ∀ i, i ≤ m0 - 1 → O.lt m0 (1 + 2 * i) :=
      flood_outward O (fun i => 1 + 2 * i) m0 (m0 - 1) (by omega) hstep_odd (by omega)
        (by intro i hi; omega) (m0 - 3) (by omega)
        (by have : 1 + 2 * (m0 - 3) = M - 5 := by omega; rw [this]; exact hpolar_seed)
    have hm0_cstar : O.lt m0 (m0 + 1) := by
      have h := hpolar (m0 / 2) (by omega)
      have heq : 1 + 2 * (m0 / 2) = m0 + 1 := by omega
      rw [heq] at h; exact h
    have hp2 : ∀ i, i ≤ m0 - 1 → O.lt (2 + 2 * i) (m0 + 1) :=
      flood_inward O (fun i => 2 + 2 * i) (m0 + 1) (m0 - 1) (by omega)
        (by intro i hi; omega) (by omega) (by intro i hi; omega)
        (m0 / 2 - 1) (by omega)
        (by have : 2 + 2 * (m0 / 2 - 1) = m0 := by omega; rw [this]; exact hm0_cstar)
    have h6_cstar : O.lt 6 (m0 + 1) := hp2 2 (by omega)
    have ht3_cstar : O.lt (M - 3) (m0 + 1) := O.trans (M - 3) 6 (m0 + 1) hA2 h6_cstar
    have h5_cstar : O.lt 5 (m0 + 1) :=
      (O.mirror_in (a := 5) (b := m0 + 1) (c := M - 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr ht3_cstar
    have ht5_cstar : O.lt (M - 5) (m0 + 1) := O.trans (M - 5) 5 (m0 + 1) hA1 h5_cstar
    have hg4 : ∀ i, i ≤ M / 4 - 1 → O.lt (m0 + 1) (3 + 4 * i) :=
      flood_outward O (fun i => 3 + 4 * i) (m0 + 1) (M / 4 - 1) (by omega)
        (by intro i hi; omega) (by omega) (by intro i hi; omega)
        (M / 8 - 1) (by omega)
        (by have : 3 + 4 * (M / 8 - 1) = m0 - 1 := by omega; rw [this]; exact hseed_m0)
    have hcstar_t5 : O.lt (m0 + 1) (M - 5) := by
      have h := hg4 (M / 4 - 2) (by omega)
      have heq : 3 + 4 * (M / 4 - 2) = M - 5 := by omega
      rw [heq] at h; exact h
    exact O.asym ht5_cstar hcstar_t5

/-! ## Section 4: NEW — All-Residues Universal Attack Theorem -/

/-- **All-Residues Universal Attack Theorem (NEW beyond Kasel 2026):**
For EVERY integer `L ≥ 30` (all 8 residues mod 8) and EVERY `D₁ ≥ 29` with `L ≥ D₁ + 1`,
no 3-AP-free linear order of `{1, …, L}` satisfies the 3 shifted attack axioms
induced by `{D₁, D₁ + 1}` on the `(c₁, c₂)`-trimmed sub-interval of length `L' ≡ 0 (mod 8)`. -/
theorem all_residues_universal_attack {L D1 : Nat} (O : APFreeOrder L)
    (hD1 : 29 ≤ D1) (hL : D1 + 1 ≤ L)
    (hA1 : let δ := D1 - 15
           let c1 := (δ + 8 - L % 8) % 8
           let c2 := δ - 2 * c1
           O.lt (L - (c2 + 5)) (c1 + 5))
    (hA2 : let δ := D1 - 15
           let c1 := (δ + 8 - L % 8) % 8
           let c2 := δ - 2 * c1
           O.lt (L - (c2 + 3)) (c1 + 6))
    (hA3 : let δ := D1 - 15
           let c1 := (δ + 8 - L % 8) % 8
           let c2 := δ - 2 * c1
           O.lt (L - (c2 + 10)) (c1 + 3)) :
    False := by
  let δ := D1 - 15
  let c1 := (δ + 8 - L % 8) % 8
  let c2 := δ - 2 * c1
  let L' := L - (c1 + c2)
  have hL'8 : L' % 8 = 0 := by omega
  have hL'16 : 16 ≤ L' := by omega
  let O' : APFreeOrder L' := {
    lt := fun a b => O.lt (c1 + a) (c1 + b)
    irrefl := fun a => O.irrefl (c1 + a)
    trans := fun a b c => O.trans (c1 + a) (c1 + b) (c1 + c)
    total := fun a b hne => O.total (c1 + a) (c1 + b) (by omega)
    ap_free := fun a b c ha hc hlt hsum =>
      O.ap_free (c1 + a) (c1 + b) (c1 + c) (by omega) (by omega) (by omega) (by omega)
  }
  have h1 : O'.lt (L' - 5) 5 := by
    dsimp [O']
    have heq : c1 + (L' - 5) = L - (c2 + 5) := by omega
    rw [heq]; exact hA1
  have h2 : O'.lt (L' - 3) 6 := by
    dsimp [O']
    have heq : c1 + (L' - 3) = L - (c2 + 3) := by omega
    rw [heq]; exact hA2
  have h3 : O'.lt (L' - 10) 3 := by
    dsimp [O']
    have heq : c1 + (L' - 10) = L - (c2 + 10) := by omega
    rw [heq]; exact hA3
  exact c3_core_unsat O' hL'8 hL'16 h1 h2 h3

/-! ## Section 5: NEW — Universal Almost-Doubling Interval Obstruction -/

/-- Auxiliary maximum of two natural numbers without external library dependencies. -/
def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

/-- Maximum of `f 0, …, f n`. -/
def maxPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => natMax (maxPrefix f n) (f (n + 1))

theorem le_maxPrefix (f : Nat → Nat) : ∀ n i, i ≤ n → f i ≤ maxPrefix f n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have heq : i = 0 := by omega
    rw [heq]
    dsimp [maxPrefix]
    omega
  | succ k ih =>
    intro i hi
    dsimp [maxPrefix, natMax]
    have hcases : i = k + 1 ∨ i ≤ k := by omega
    cases hcases with
    | inl heq =>
      rw [heq]
      by_cases hcmp : maxPrefix f k ≤ f (k + 1)
      · rw [if_pos hcmp]; omega
      · rw [if_neg hcmp]; omega
    | inr hle =>
      have hprev := ih i hle
      by_cases hcmp : maxPrefix f k ≤ f (k + 1)
      · rw [if_pos hcmp]; omega
      · rw [if_neg hcmp]; exact hprev

/-- **Universal Almost-Doubling Interval Obstruction (NEW beyond Kasel 2026):**
No 3-permutable set `S ⊆ ℕ` can contain arbitrarily large intervals `(A, B]` with
bounded additive deficit `2 * A ≤ B + C` (for a fixed `C : Nat`). -/
theorem universal_almost_doubling_obstruction (S : Nat → Prop) (C : Nat)
    (hS : Is3Permutable S)
    (hint : ∀ N, ∃ A B, N ≤ A ∧ N ≤ B - A ∧ 2 * A ≤ B + C ∧ ∀ v, A < v → v ≤ B → S v) :
    False := by
  cases hS with
  | intro π hπ =>
    have hsurj := hπ.2.2.1
    have hnoap := hπ.2.2.2
    -- Step 1: Extract two consecutive elements `x, x + 1 ∈ S` with `x ≥ C + 30`.
    cases hint (C + 31) with
    | intro A0 hA0 =>
      cases hA0 with
      | intro B0 hB0 =>
        let x := B0 - 1
        have hx_lo : C + 30 ≤ x := by omega
        have hx_in : S x := hB0.2.2.2 x (by omega) (by omega)
        have hx1_in : S (x + 1) := hB0.2.2.2 (x + 1) (by omega) (by omega)
        cases hsurj x hx_in with
        | intro px hpx =>
          cases hsurj (x + 1) hx1_in with
          | intro px1 hpx1 =>
            let P := natMax px px1
            have hpxP : px ≤ P := by
              dsimp [P, natMax]
              by_cases h : px ≤ px1
              · rw [if_pos h]; omega
              · rw [if_neg h]; omega
            have hpx1P : px1 ≤ P := by
              dsimp [P, natMax]
              by_cases h : px ≤ px1
              · rw [if_pos h]; omega
              · rw [if_neg h]; omega
            let Mmax := maxPrefix π P
            -- Step 2: Pick one interval `(A, B] ⊆ S` strictly above `Mmax` and wide enough.
            cases hint (Mmax + x + 2) with
            | intro A hA =>
              cases hA with
              | intro B hB =>
                let B' := if B ≤ 2 * A then B else 2 * A
                let L := B' - A
                let d := 2 * A - B'
                let D1 := x - d
                have hB'leB : B' ≤ B := by
                  dsimp [B']
                  by_cases h : B ≤ 2 * A
                  · rw [if_pos h]; omega
                  · rw [if_neg h]; omega
                have hB'le2A : B' ≤ 2 * A := by
                  dsimp [B']
                  by_cases h : B ≤ 2 * A
                  · rw [if_pos h]; omega
                  · rw [if_neg h]; omega
                have hd_le_C : d ≤ C := by
                  dsimp [d, B']
                  by_cases h : B ≤ 2 * A
                  · rw [if_pos h]; omega
                  · rw [if_neg h]; omega
                have hD1 : 29 ≤ D1 := by omega
                have hL : D1 + 1 ≤ L := by
                  dsimp [L, B']
                  by_cases h : B ≤ 2 * A
                  · rw [if_pos h]; omega
                  · rw [if_neg h]; omega
                have hpos : ∀ v, 1 ≤ v → v ≤ L → ∃ p, π p = A + v ∧ P < p := by
                  intro v hv1 hvL
                  have hSv : S (A + v) := hB.2.2.2 (A + v) (by omega) (by omega)
                  cases hsurj (A + v) hSv with
                  | intro p hp =>
                    refine ⟨p, hp, ?_⟩
                    by_cases hle : p ≤ P
                    · have hbound := le_maxPrefix π P p hle
                      omega
                    · omega
                let posOf : Nat → Nat := fun v =>
                  if h : 1 ≤ v ∧ v ≤ L then Classical.choose (hpos v h.1 h.2) else 0
                have hpos_spec : ∀ v, 1 ≤ v → v ≤ L →
                    π (posOf v) = A + v ∧ P < posOf v := by
                  intro v hv1 hvL
                  have hcond : 1 ≤ v ∧ v ≤ L := ⟨hv1, hvL⟩
                  dsimp [posOf]
                  rw [dif_pos hcond]
                  exact Classical.choose_spec (hpos v hv1 hvL)
                -- Total injective key on all of `Nat` agreeing with `posOf` on `{1, …, L}`.
                let key : Nat → Nat := fun v =>
                  if 1 ≤ v ∧ v ≤ L then 2 * posOf v else 2 * v + 1
                have hkey_in : ∀ v, 1 ≤ v → v ≤ L → key v = 2 * posOf v := by
                  intro v hv1 hvL
                  dsimp [key]
                  rw [if_pos ⟨hv1, hvL⟩]
                have hkey_inj : ∀ a b, key a = key b → a = b := by
                  intro a b heq
                  dsimp [key] at heq
                  by_cases ha : 1 ≤ a ∧ a ≤ L
                  · by_cases hb : 1 ≤ b ∧ b ≤ L
                    · rw [if_pos ha, if_pos hb] at heq
                      have hpos_eq : posOf a = posOf b := by omega
                      have hπeq := congrArg π hpos_eq
                      rw [(hpos_spec a ha.1 ha.2).1, (hpos_spec b hb.1 hb.2).1] at hπeq
                      omega
                    · rw [if_pos ha, if_neg hb] at heq; omega
                  · by_cases hb : 1 ≤ b ∧ b ≤ L
                    · rw [if_neg ha, if_pos hb] at heq; omega
                    · rw [if_neg ha, if_neg hb] at heq; omega
                let O : APFreeOrder L := {
                  lt := fun a b => key a < key b
                  irrefl := fun a => by omega
                  trans := fun a b c hab hbc => by omega
                  total := fun a b hne => by
                    have hkne : key a ≠ key b := fun h => hne (hkey_inj a b h)
                    omega
                  ap_free := by
                    intro a b c ha hc hlt hsum
                    have haL : a ≤ L := by omega
                    have hb1 : 1 ≤ b := by omega
                    have hbL : b ≤ L := by omega
                    have hc1 : 1 ≤ c := by omega
                    rw [hkey_in a ha haL, hkey_in b hb1 hbL, hkey_in c hc1 hc]
                    have has := hpos_spec a ha haL
                    have hbs := hpos_spec b hb1 hbL
                    have hcs := hpos_spec c hc1 hc
                    constructor
                    · intro hab
                      by_cases hcb : posOf c < posOf b
                      · omega
                      · exfalso
                        have hne : posOf c ≠ posOf b := by
                          intro h
                          have := congrArg π h
                          rw [hcs.1, hbs.1] at this; omega
                        apply hnoap
                        refine ⟨posOf a, posOf b, posOf c, by omega, by omega, Or.inl ?_⟩
                        rw [has.1, hbs.1, hcs.1]; omega
                    · intro hcb
                      by_cases hab : posOf a < posOf b
                      · omega
                      · exfalso
                        have hne : posOf a ≠ posOf b := by
                          intro h
                          have := congrArg π h
                          rw [has.1, hbs.1] at this; omega
                        apply hnoap
                        refine ⟨posOf c, posOf b, posOf a, by omega, by omega, Or.inr ?_⟩
                        rw [has.1, hbs.1, hcs.1]; omega
                }
                -- Helper: attacker `xatt` at position `patt ≤ P` forces `O.lt z v`.
                have hattack : ∀ (xatt patt v z : Nat),
                    π patt = xatt → patt ≤ P → xatt < A + 1 →
                    1 ≤ v → v ≤ L → 1 ≤ z → z ≤ L →
                    xatt + (A + z) = 2 * (A + v) →
                    O.lt z v := by
                  intro xatt patt v z hpatt hple hxlt hv1 hvL hz1 hzL hsum
                  dsimp [O]
                  rw [hkey_in z hz1 hzL, hkey_in v hv1 hvL]
                  have hvspec := hpos_spec v hv1 hvL
                  have hzspec := hpos_spec z hz1 hzL
                  by_cases hlt : posOf z < posOf v
                  · omega
                  · exfalso
                    have hne : posOf z ≠ posOf v := by
                      intro h
                      have := congrArg π h
                      rw [hzspec.1, hvspec.1] at this; omega
                    apply hnoap
                    refine ⟨patt, posOf v, posOf z, by omega, by omega, Or.inl ?_⟩
                    rw [hpatt, hvspec.1, hzspec.1]; omega
                -- Verify the 3 shifted axioms of `all_residues_universal_attack`.
                let δ := D1 - 15
                let c1 := (δ + 8 - L % 8) % 8
                let c2 := δ - 2 * c1
                have hA1 : O.lt (L - (c2 + 5)) (c1 + 5) :=
                  hattack x px (c1 + 5) (L - (c2 + 5)) hpx hpxP (by omega)
                    (by omega) (by omega) (by omega) (by omega) (by omega)
                have hA2 : O.lt (L - (c2 + 3)) (c1 + 6) :=
                  hattack x px (c1 + 6) (L - (c2 + 3)) hpx hpxP (by omega)
                    (by omega) (by omega) (by omega) (by omega) (by omega)
                have hA3 : O.lt (L - (c2 + 10)) (c1 + 3) :=
                  hattack (x + 1) px1 (c1 + 3) (L - (c2 + 10)) hpx1 hpx1P (by omega)
                    (by omega) (by omega) (by omega) (by omega) (by omega)
                exact all_residues_universal_attack O hD1 hL hA1 hA2 hA3

/-! ## Section 6: Corollaries (Canonical Dyadic Set & Alternating-Interval Partitions) -/

theorem two_pow_ge_succ : ∀ k : Nat, k + 1 ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
    omega

/-- The canonical dyadic candidate `S_A = ⋃_{k ≥ 1} (2^{2k-1}, 2^{2k}]`. -/
def CanonicalDyadic (v : Nat) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ 2 ^ (2 * k - 1) < v ∧ v ≤ 2 ^ (2 * k)

/-- **Kasel's Main Theorem (Theorem 21) as a Corollary:**
The canonical dyadic set `S_A` is not 3-permutable. -/
theorem canonical_dyadic_not_3permutable : ¬ Is3Permutable CanonicalDyadic := by
  intro hS
  apply universal_almost_doubling_obstruction CanonicalDyadic 0 hS
  intro N
  let k := N + 1
  refine ⟨2 ^ (2 * k - 1), 2 ^ (2 * k), ?_, ?_, ?_, ?_⟩
  · have h1 := two_pow_ge_succ (2 * k - 1)
    omega
  · have hpow : 2 ^ (2 * k) = 2 ^ (2 * k - 1) * 2 := by
      have heq : 2 * k = (2 * k - 1) + 1 := by omega
      rw [heq]; rfl
    have h1 := two_pow_ge_succ (2 * k - 1)
    omega
  · have hpow : 2 ^ (2 * k) = 2 ^ (2 * k - 1) * 2 := by
      have heq : 2 * k = (2 * k - 1) + 1 := by omega
      rw [heq]; rfl
    omega
  · intro v hv1 hv2
    exact ⟨k, by omega, hv1, hv2⟩

/-- **Alternating-Interval Partition Obstruction for Erdős #197 (NEW):**
For any boundary sequence `u : Nat → Nat` partitioning `{v | u 0 < v}` into alternating
intervals `A = ⋃_k (u (2k), u (2k+1)]` and `B = ⋃_k (u (2k+1), u (2k+2)]`, if there is a
constant `C` such that arbitrarily large blocks satisfy `2 * u k ≤ u (k + 1) + C`, then
`A` and `B` cannot both be 3-permutable. -/
theorem alternating_interval_partition_obstruction (u : Nat → Nat) (C : Nat)
    (hbig : ∀ N, ∃ k, N ≤ u k ∧ N ≤ u (k + 1) - u k ∧ 2 * u k ≤ u (k + 1) + C) :
    ¬ (Is3Permutable (fun v => ∃ k, u (2 * k) < v ∧ v ≤ u (2 * k + 1)) ∧
       Is3Permutable (fun v => ∃ k, u (2 * k + 1) < v ∧ v ≤ u (2 * k + 2))) := by
  intro hboth
  have hA := hboth.1
  have hB := hboth.2
  by_cases heven_inf : ∀ N, ∃ k, N ≤ u (2 * k) ∧ N ≤ u (2 * k + 1) - u (2 * k) ∧
      2 * u (2 * k) ≤ u (2 * k + 1) + C
  · apply universal_almost_doubling_obstruction
      (fun v => ∃ k, u (2 * k) < v ∧ v ≤ u (2 * k + 1)) C hA
    intro N
    cases heven_inf N with
    | intro k hk =>
      exact ⟨u (2 * k), u (2 * k + 1), hk.1, hk.2.1, hk.2.2, fun v hv1 hv2 => ⟨k, hv1, hv2⟩⟩
  · -- If even indices fail to witness arbitrarily large `N`, then all sufficiently large
    -- witnesses from `hbig` must have odd index `2 * k + 1`.
    apply universal_almost_doubling_obstruction
      (fun v => ∃ k, u (2 * k + 1) < v ∧ v ≤ u (2 * k + 2)) C hB
    intro N
    have hnot : ∃ N0, ∀ k, ¬ (N0 ≤ u (2 * k) ∧ N0 ≤ u (2 * k + 1) - u (2 * k) ∧
        2 * u (2 * k) ≤ u (2 * k + 1) + C) := by
      by_cases h : ∃ N0, ∀ k, ¬ (N0 ≤ u (2 * k) ∧ N0 ≤ u (2 * k + 1) - u (2 * k) ∧
          2 * u (2 * k) ≤ u (2 * k + 1) + C)
      · exact h
      · exfalso
        apply heven_inf
        intro M
        by_cases hM : ∃ k, M ≤ u (2 * k) ∧ M ≤ u (2 * k + 1) - u (2 * k) ∧
            2 * u (2 * k) ≤ u (2 * k + 1) + C
        · exact hM
        · exfalso
          apply h
          refine ⟨M, fun k hk => hM ⟨k, hk⟩⟩
    cases hnot with
    | intro N0 hN0 =>
      cases hbig (natMax N N0) with
      | intro m hm =>
        have hN_le : N ≤ natMax N N0 := by
          dsimp [natMax]; by_cases hc : N ≤ N0
          · rw [if_pos hc]; omega
          · rw [if_neg hc]; omega
        have hN0_le : N0 ≤ natMax N N0 := by
          dsimp [natMax]; by_cases hc : N ≤ N0
          · rw [if_pos hc]; omega
          · rw [if_neg hc]; omega
        have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
        cases hpar with
        | inl hev =>
          exfalso
          have hm_eq : m = 2 * (m / 2) := by omega
          rw [hm_eq] at hm
          exact hN0 (m / 2) ⟨by omega, by omega, hm.2.2⟩
        | inr hodd =>
          have hm_eq : m = 2 * (m / 2) + 1 := by omega
          have hm1_eq : m + 1 = 2 * (m / 2) + 2 := by omega
          rw [hm_eq, hm1_eq] at hm
          exact ⟨u (2 * (m / 2) + 1), u (2 * (m / 2) + 2), by omega, by omega, hm.2.2,
            fun v hv1 hv2 => ⟨m / 2, hv1, hv2⟩⟩

/-! ## Section 7: Orbit Obstruction and Ray Piercing -/

theorem no_infinite_descending_nat (g : Nat → Nat) (h : ∀ k, g (k + 1) < g k) : False := by
  have hbound : ∀ m k, g (k + m) + m ≤ g k := by
    intro m
    induction m with
    | zero => intro k; omega
    | succ m ih =>
      intro k
      have h1 := ih k
      have h2 := h (k + m)
      omega
  have h0 := hbound (g 0 + 1) 0
  omega

/-- **Orbit Obstruction:** No 3-permutable set `S` can contain a strictly increasing orbit
`u (k + 1) = 2 * u k - f k` whose reflectors `f k` all lie in a finite subset of `S`
(bounded in `π`-position). -/
theorem orbit_obstruction (S : Nat → Prop) (hS : Is3Permutable S)
    (u f : Nat → Nat) (B : Nat)
    (hinc : ∀ k, u k < u (k + 1))
    (hrec : ∀ k, f k + u (k + 1) = 2 * u k)
    (huS : ∀ k, S (u k))
    (hfS : ∀ k, S (f k))
    (hf_bdd : ∀ k, f k ≤ B) :
    False := by
  cases hS with
  | intro π hπ =>
    have hsurj := hπ.2.2.1
    have hnoap := hπ.2.2.2
    -- Every `f k` lies in `{0, …, B}`; bound their `π`-positions by a single `Q`.
    have hpos_all : ∀ v, ∃ p, S v → π p = v := by
      intro v
      by_cases hv : S v
      · cases hsurj v hv with
        | intro p hp => exact ⟨p, fun _ => hp⟩
      · exact ⟨0, fun h => False.elim (hv h)⟩
    let posVal : Nat → Nat := fun v => Classical.choose (hpos_all v)
    have hposVal_spec : ∀ v, S v → π (posVal v) = v := fun v hv =>
      Classical.choose_spec (hpos_all v) hv
    let Q := maxPrefix posVal B
    let Mmax := maxPrefix π Q
    -- Since `u` is strictly increasing, `u k ≥ k`, so for `k ≥ Mmax + B + 1` we have
    -- `u k > Mmax` (hence `posVal (u k) > Q`) and `u k > B ≥ f k`.
    have hu_ge : ∀ k, k ≤ u k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        have := hinc k
        omega
    let K := Mmax + B + 1
    have hstep_desc : ∀ m, posVal (u (K + (m + 1))) < posVal (u (K + m)) := by
      intro m
      let k := K + m
      have huk_gt : Mmax < u k := by
        have := hu_ge k
        omega
      have hfk_lt : f k < u k := by
        have := hu_ge k
        have := hf_bdd k
        omega
      have hp_fk_le : posVal (f k) ≤ Q := le_maxPrefix posVal B (f k) (hf_bdd k)
      have hp_uk_gt : Q < posVal (u k) := by
        by_cases hle : posVal (u k) ≤ Q
        · have hb := le_maxPrefix π Q (posVal (u k)) hle
          rw [hposVal_spec (u k) (huS k)] at hb
          omega
        · omega
      by_cases hlt : posVal (u (k + 1)) < posVal (u k)
      · exact hlt
      · exfalso
        have hne : posVal (u (k + 1)) ≠ posVal (u k) := by
          intro h
          have hπeq := congrArg π h
          rw [hposVal_spec (u (k + 1)) (huS (k + 1)), hposVal_spec (u k) (huS k)] at hπeq
          have := hinc k
          omega
        apply hnoap
        refine ⟨posVal (f k), posVal (u k), posVal (u (k + 1)), by omega, by omega, Or.inl ?_⟩
        rw [hposVal_spec (f k) (hfS k), hposVal_spec (u k) (huS k),
          hposVal_spec (u (k + 1)) (huS (k + 1))]
        have := hinc k
        have := hrec k
        omega
    exact no_infinite_descending_nat (fun m => posVal (u (K + m))) hstep_desc

/-- **Ray Piercing for Erdős #197:** In any 2-partition `ℕ = A ∪ B` where `A` is
3-permutable, every affine doubling ray `{a + 2^k * d}` based at `a ∈ A` with `d ≥ 1`
meets `B` infinitely often. -/
theorem ray_piercing (A B : Nat → Prop) (hcover : ∀ n, A n ∨ B n)
    (hA : Is3Permutable A) (a d : Nat) (ha : A a) (hd : 1 ≤ d) :
    ∀ K, ∃ k, K ≤ k ∧ B (a + 2 ^ k * d) := by
  intro K
  by_cases hex : ∃ k, K ≤ k ∧ B (a + 2 ^ k * d)
  · exact hex
  · exfalso
    have hallA : ∀ m, A (a + 2 ^ (K + m) * d) := by
      intro m
      cases hcover (a + 2 ^ (K + m) * d) with
      | inl h => exact h
      | inr h => exact False.elim (hex ⟨K + m, by omega, h⟩)
    apply orbit_obstruction A hA (fun m => a + 2 ^ (K + m) * d) (fun _ => a) a
    · intro m
      have hpow : 2 ^ (K + (m + 1)) = 2 ^ (K + m) * 2 := by
        have heq : K + (m + 1) = (K + m) + 1 := by omega
        rw [heq]; rfl
      have hpos := two_pow_ge_succ (K + m)
      rw [hpow]
      have hmul : 1 ≤ 2 ^ (K + m) * d := Nat.mul_pos (by omega) (by omega)
      have hassoc : 2 ^ (K + m) * 2 * d = 2 ^ (K + m) * d + 2 ^ (K + m) * d := by
        rw [Nat.mul_right_comm, Nat.mul_two]
      omega
    · intro m
      have hpow : 2 ^ (K + (m + 1)) = 2 ^ (K + m) * 2 := by
        have heq : K + (m + 1) = (K + m) + 1 := by omega
        rw [heq]; rfl
      rw [hpow]
      have hassoc : 2 ^ (K + m) * 2 * d = 2 ^ (K + m) * d + 2 ^ (K + m) * d := by
        rw [Nat.mul_right_comm, Nat.mul_two]
      omega
    · exact hallA
    · intro _; exact ha
    · intro _; omega

end Erdos197W11

#print axioms Erdos197W11.c3_core_unsat
#print axioms Erdos197W11.all_residues_universal_attack
#print axioms Erdos197W11.universal_almost_doubling_obstruction
#print axioms Erdos197W11.canonical_dyadic_not_3permutable
#print axioms Erdos197W11.alternating_interval_partition_obstruction
#print axioms Erdos197W11.orbit_obstruction
#print axioms Erdos197W11.ray_piercing
