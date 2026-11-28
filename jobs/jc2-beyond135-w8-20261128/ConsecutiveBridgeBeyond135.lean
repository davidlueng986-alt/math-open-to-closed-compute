import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace JC2.ConsecutiveBridgeBeyond135

/-!
# Wave 8: Regular–Horizontal Chart Bridge, Consecutive `G = 2` Lock,
# Exact Regime 3 Endpoint 2 Count, and Case I Regular-Corner Elimination Above 135

This file formalizes two self-contained advances for the 2D Jacobian Conjecture (`JC2`):

* **Part I (Frontier A — Consecutive `(k+1, k)` at `G = 2` & Regime 3 Endpoint 2)**:
  1. Regular-chart (`j = (p₁ + p₂) s > 2 - m`) and horizontal-chart (`ℓ = p₁ s > 1 - d`)
     prefix index ranges coincide identically on `1 - g ≤ s ≤ g'`.
  2. Algebraic uniqueness of the shared prefix coefficients (`β_{(p₁+p₂)s} = c_{p₁ s}`),
     locking `e = (p₁ + p₂) D`, `e_x = p₁ D`, and `N = (p₁ - p₂) D` to a single divisor `D ∣ G`.
  3. On `(p₁, p₂) = (k+1, k)`: `N = D`, `e = (2k+1) N`, `e_x = (k+1) N`, and `2 ∣ e ↔ 2 ∣ N`.
     At `G = 2`, the mixed state `(N = 1, e = 2(2k+1))` is impossible, locking the entire
     surviving `G = 2` barrier to `(D, N, e, e_x) = (2, 2, 2(2k+1), 2(k+1))`.
  4. Exact Regime 3 Endpoint 2 surviving rotation count `p₂ * D - 1` (unique `ω = -1` at
     `k = 1, D = 2`; empty at `k = 1, D = 1`).
  5. Anti-fake-closure Laurent Keller witness (`P = U^4, Q = U^6 + (1/4) U^{-3} V` with
     `U = 2 x^2 y, V = (2 x)^{-1}`) verifying `[P, Q] = 1` at `G = 2, D = 2`.

* **Part II (Frontier B — Case I Regular-Corner Lattice-Step Elimination Above 135)**:
  1. Exact Case I direction equation `ρ * ((m + n) * a - l) = s * (l * ((m + n) * b - 1))`
     and exact `l = 1` GCD reduction `gcd((m+n)b - 1, (m+n)a - 1) = gcd(b - a, (m+n)a - 1)`.
  2. Infinite-family Case I eliminations:
     - ALL consecutive corners `(G k, G (k + 1))` for all `G ≥ 1, k ≥ 1, m, n ≥ 2`;
     - ALL corners with `(b - a) ∣ a`;
     - ALL `b = 3 a` corners with `2 ∣ (m + n) * a` (covers degree 140, 144, 160 families);
     - ALL `b = 4 a` corners with `(m + n) * a % 3 ≠ 1` (covers degree 150, 160 families);
     - ALL fractional-chart corners with `l = m + n` and `gcd(l * b - 1, a - 1) = 1`,
       specifically eliminating Case I on the open degree-150 chain `(16/5, 6)` and
       on `(18/5, 8)` for both `(3, 2)` and `(2, 3)`.
-/

/-! ## Helper Coprimality Lemmas -/

private theorem coprime_two_of_mod_two_eq_one (x : ℕ) (hodd : x % 2 = 1) :
    Nat.Coprime 2 x := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd2 : Nat.gcd 2 x ∣ 2 := Nat.gcd_dvd_left 2 x
  have hdx : Nat.gcd 2 x ∣ x := Nat.gcd_dvd_right 2 x
  have hle : Nat.gcd 2 x ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : 0 < Nat.gcd 2 x := Nat.pos_of_dvd_of_pos hd2 (by decide)
  have hne2 : Nat.gcd 2 x ≠ 2 := by
    intro h2
    rw [h2] at hdx
    rcases hdx with ⟨c, hc⟩
    omega
  omega

private theorem coprime_three_of_mod_three_ne_zero (x : ℕ) (hmod : x % 3 ≠ 0) :
    Nat.Coprime 3 x := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd3 : Nat.gcd 3 x ∣ 3 := Nat.gcd_dvd_left 3 x
  have hdx : Nat.gcd 3 x ∣ x := Nat.gcd_dvd_right 3 x
  have hle : Nat.gcd 3 x ≤ 3 := Nat.le_of_dvd (by decide) hd3
  have hpos : 0 < Nat.gcd 3 x := Nat.pos_of_dvd_of_pos hd3 (by decide)
  have hne2 : Nat.gcd 3 x ≠ 2 := by
    intro h2
    rw [h2] at hd3
    rcases hd3 with ⟨c, hc⟩
    omega
  have hne3 : Nat.gcd 3 x ≠ 3 := by
    intro h3
    rw [h3] at hdx
    rcases hdx with ⟨c, hc⟩
    omega
  omega

/-! ## Part I: Regular–Horizontal Chart Bridge & Consecutive `G = 2` Lock -/

/-- Regular-chart prefix index range: for `p₁ > p₂ ≥ 1` and `g ≥ 1`,
`(p₁ + p₂) * s > 2 - g * (p₁ + p₂)` holds iff `s ≥ 1 - g`. -/
theorem reg_prefix_index_iff (p₁ p₂ g : ℕ) (s : ℤ)
    (hp₁ : p₂ < p₁) (hp₂ : 1 ≤ p₂) :
    ((p₁ + p₂ : ℕ) : ℤ) * s > 2 - (g : ℤ) * ((p₁ + p₂ : ℕ) : ℤ) ↔ 1 - (g : ℤ) ≤ s := by
  have hsum : (3 : ℤ) ≤ ((p₁ + p₂ : ℕ) : ℤ) := by omega
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hle : s + (g : ℤ) ≤ 0 := by omega
    have hmul : ((p₁ + p₂ : ℕ) : ℤ) * (s + (g : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    linarith
  · intro h
    have hge : 1 ≤ s + (g : ℤ) := by omega
    have hmul : ((p₁ + p₂ : ℕ) : ℤ) * 1 ≤ ((p₁ + p₂ : ℕ) : ℤ) * (s + (g : ℤ)) :=
      mul_le_mul_of_nonneg_left hge (by omega)
    linarith

/-- Horizontal-chart prefix index range: for `p₁ ≥ 2`,
`p₁ * s > 1 - g * p₁` holds iff `s ≥ 1 - g`. -/
theorem horiz_prefix_index_iff (p₁ g : ℕ) (s : ℤ) (hp₁ : 2 ≤ p₁) :
    (p₁ : ℤ) * s > 1 - (g : ℤ) * (p₁ : ℤ) ↔ 1 - (g : ℤ) ≤ s := by
  have hp₁z : (2 : ℤ) ≤ (p₁ : ℤ) := by omega
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hle : s + (g : ℤ) ≤ 0 := by omega
    have hmul : (p₁ : ℤ) * (s + (g : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    linarith
  · intro h
    have hge : 1 ≤ s + (g : ℤ) := by omega
    have hmul : (p₁ : ℤ) * 1 ≤ (p₁ : ℤ) * (s + (g : ℤ)) :=
      mul_le_mul_of_nonneg_left hge (by omega)
    linarith

/-- Both the regular and horizontal charts have the exact same integer prefix index range. -/
theorem prefix_index_range_eq (p₁ p₂ g : ℕ) (s : ℤ)
    (hp₁ : p₂ < p₁) (hp₂ : 1 ≤ p₂) :
    (((p₁ + p₂ : ℕ) : ℤ) * s > 2 - (g : ℤ) * ((p₁ + p₂ : ℕ) : ℤ)) ↔
      ((p₁ : ℤ) * s > 1 - (g : ℤ) * (p₁ : ℤ)) := by
  rw [reg_prefix_index_iff p₁ p₂ g s hp₁ hp₂, horiz_prefix_index_iff p₁ g s (by omega)]

/-- Algebraic uniqueness of the shared prefix coefficients: if two bounded-above coefficient
families `β, c : ℤ → α` (with `α` an additive group) agree at every top-monomial difference
on `s ≥ 1 - g` (expressed via descending induction from `g'`), then `β s = c s` for all
`1 - g ≤ s ≤ g'`. -/
theorem chart_bridge_coeff_eq {α : Type*} [AddGroup α]
    (β c : ℤ → α) (g g' : ℤ)
    (hstep : ∀ s₀ : ℤ, 1 - g ≤ s₀ → s₀ ≤ g' →
      (∀ s, s₀ < s → s ≤ g' → β s = c s) → β s₀ - c s₀ = 0) :
    ∀ s : ℤ, 1 - g ≤ s → s ≤ g' → β s = c s := by
  intro s hs_lo hs_hi
  suffices ∀ n : ℕ, ∀ s : ℤ, 1 - g ≤ s → s ≤ g' → (g' - s).toNat ≤ n → β s = c s by
    exact this (g' - s).toNat s hs_lo hs_hi le_rfl
  intro n
  induction n with
  | zero =>
    intro s hs_lo hs_hi h0
    have hs_eq : s = g' := by omega
    have hdiff := hstep s hs_lo hs_hi (fun t ht1 ht2 => by omega)
    exact sub_eq_zero.mp hdiff
  | succ k ih =>
    intro s hs_lo hs_hi hk
    have hdiff : β s - c s = 0 := hstep s hs_lo hs_hi fun t ht1 ht2 =>
      ih t (by omega) ht2 (by omega)
    exact sub_eq_zero.mp hdiff

/-- Divisor Lock: when the shared prefix divisor `D` satisfies `e = (p₁ + p₂) * D` and
`e_x = p₁ * D`, the horizontal multiplicity `N = (d - r) * e_x / d` equals `(p₁ - p₂) * D`. -/
theorem divisor_lock_N (p₁ p₂ g D : ℕ) (hg : 0 < g) (hp₁ : 0 < p₁) :
    (g * p₁ - g * p₂) * (p₁ * D) / (g * p₁) = (p₁ - p₂) * D := by
  have hnum : (g * p₁ - g * p₂) * (p₁ * D) = (g * p₁) * ((p₁ - p₂) * D) := by
    rw [← Nat.mul_sub_left_distrib]
    ring
  rw [hnum, Nat.mul_div_cancel_left _ (Nat.mul_pos hg hp₁)]

/-- On the consecutive multiplicity family `(p₁, p₂) = (k + 1, k)`, `N = D`,
`e = (2k + 1) * N`, and `e_x = (k + 1) * N`. -/
theorem consecutive_divisor_lock (k g D : ℕ) (hg : 0 < g) :
    let p₁ := k + 1
    let p₂ := k
    let N := (g * p₁ - g * p₂) * (p₁ * D) / (g * p₁)
    N = D ∧ (p₁ + p₂) * D = (2 * k + 1) * N ∧ p₁ * D = (k + 1) * N := by
  have hN : (g * (k + 1) - g * k) * ((k + 1) * D) / (g * (k + 1)) = D := by
    have h := divisor_lock_N (k + 1) k g D hg (by omega)
    simpa using h
  refine ⟨hN, ?_, ?_⟩
  · rw [hN]; ring
  · rw [hN]

/-- Parity Lock on `(k + 1, k)`: `2 ∣ (2k + 1) * N ↔ 2 ∣ N`, i.e., `v₂(e) = v₂(N)`. -/
theorem consecutive_parity_lock (k N : ℕ) :
    2 ∣ (2 * k + 1) * N ↔ 2 ∣ N := by
  have hcop : Nat.Coprime 2 (2 * k + 1) := coprime_two_of_mod_two_eq_one (2 * k + 1) (by omega)
  constructor
  · intro h
    exact hcop.dvd_of_dvd_mul_left h
  · intro h
    exact dvd_mul_of_dvd_right h (2 * k + 1)

/-- Consecutive `G = 2` Dichotomy: when `D ∣ 2`, either `D = 1` (both `SECANT-PREFIX`
parity `¬ 2 ∣ e` and horizontal `N = 1 ≤ 2` hold) or `D = 2` (locked to
`(D, N, e, e_x) = (2, 2, 2*(2k+1), 2*(k+1))`). In particular, the mixed state
`(N = 1, 2 ∣ e)` is impossible. -/
theorem consecutive_G2_dichotomy (k D : ℕ) (hD : D ∣ 2) :
    (D = 1 ∧ ¬ (2 ∣ (2 * k + 1) * D)) ∨
      (D = 2 ∧ (2 * k + 1) * D = 2 * (2 * k + 1) ∧ (k + 1) * D = 2 * (k + 1)) := by
  have hle : D ≤ 2 := Nat.le_of_dvd (by decide) hD
  have hpos : 0 < D := Nat.pos_of_dvd_of_pos hD (by decide)
  have hcases : D = 1 ∨ D = 2 := by omega
  rcases hcases with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    rw [consecutive_parity_lock]
    decide
  · right
    refine ⟨rfl, by ring, by ring⟩

/-- For odd `G`, `D ∣ G` and `D ≤ 2` forces `D = 1`. -/
theorem consecutive_odd_G_horizontal_iff (G D : ℕ) (hodd : G % 2 = 1) (hDG : D ∣ G) :
    D ≤ 2 ↔ D = 1 := by
  have hpos : 0 < D := Nat.pos_of_dvd_of_pos hDG (by omega)
  constructor
  · intro hle
    have hne2 : D ≠ 2 := by
      intro h2
      subst h2
      rcases hDG with ⟨c, hc⟩
      omega
    omega
  · intro h1; omega

/-- Regime 3 Endpoint 2 divisibility reduction: for `D ∣ g` and `p₁ > 0`,
`g * p₁ ∣ m * (p₁ * D) ↔ (g / D) ∣ m`. -/
theorem endpoint2_divisibility_iff (g p₁ D m : ℕ)
    (hp₁ : 0 < p₁) (hD : 0 < D) (hDg : D ∣ g) :
    g * p₁ ∣ m * (p₁ * D) ↔ (g / D) ∣ m := by
  have hqD : (g / D) * D = g := Nat.div_mul_cancel hDg
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h1 : m * (p₁ * D) = ((g / D) * c) * (p₁ * D) := by
      calc m * (p₁ * D) = g * p₁ * c := hc
        _ = ((g / D) * D) * p₁ * c := by rw [hqD]
        _ = ((g / D) * c) * (p₁ * D) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp₁ hD) h1
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    calc (g / D * c) * (p₁ * D) = ((g / D) * D) * p₁ * c := by ring
      _ = g * p₁ * c := by rw [hqD]

/-- Exact Regime 3 Endpoint 2 surviving rotation count:
the number of `m ∈ {1, ..., g * p₂ - 1}` with `g * p₁ ∣ m * (p₁ * D)` is exactly
`p₂ * D - 1`. -/
theorem endpoint2_exact_count (g p₁ p₂ D : ℕ)
    (hg : 0 < g) (hp₁ : 0 < p₁) (hD : 0 < D) (hDg : D ∣ g) :
    ((Finset.Ioo 0 (g * p₂)).filter (fun m => g * p₁ ∣ m * (p₁ * D))).card =
      p₂ * D - 1 := by
  set q := g / D
  have hqD : q * D = g := Nat.div_mul_cancel hDg
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, zero_mul] at hqD; omega
    · exact hpos
  have hbij :
      (Finset.Ioo 0 (p₂ * D)).card =
        ((Finset.Ioo 0 (g * p₂)).filter (fun m => g * p₁ ∣ m * (p₁ * D))).card := by
    refine Finset.card_bij (fun k _ => k * q) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioo] at hk
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨Nat.mul_pos hk.1 hq_pos, ?_⟩, ?_⟩
      · calc k * q < (p₂ * D) * q := Nat.mul_lt_mul_of_pos_right hk.2 hq_pos
          _ = (q * D) * p₂ := by ring
          _ = g * p₂ := by rw [hqD]
      · refine ⟨k, ?_⟩
        calc (k * q) * (p₁ * D) = ((q * D) * p₁) * k := by ring
          _ = (g * p₁) * k := by rw [hqD]
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hq_pos heq
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Ioo] at hm
      have hdvd_q : q ∣ m := (endpoint2_divisibility_iff g p₁ D m hp₁ hD hDg).mp hm.2
      rcases hdvd_q with ⟨k, rfl⟩
      refine ⟨k, ?_, by ring⟩
      rw [Finset.mem_Ioo]
      constructor
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp at hm
        · exact hkpos
      · have hlt : q * k < q * (p₂ * D) := by
          calc q * k < g * p₂ := hm.1.2
            _ = (q * D) * p₂ := by rw [hqD]
            _ = q * (p₂ * D) := by ring
        exact Nat.lt_of_mul_lt_mul_left hlt
  rw [← hbij, Nat.card_Ioo]
  omega

/-- At `k = 1, D = 1` (`p₁ = 2, p₂ = 1`), zero Endpoint 2 rotation angles survive. -/
theorem endpoint2_consecutive_k1_D1_empty (g : ℕ) (hg : 0 < g) :
    ((Finset.Ioo 0 (g * 1)).filter (fun m => g * 2 ∣ m * (2 * 1))).card = 0 := by
  have h := endpoint2_exact_count g 2 1 1 hg (by decide) (by decide) (one_dvd g)
  simpa using h

/-- At `k = 1, D = 2` (the sole surviving `G = 2` state at `k = 1`), there is a unique
surviving Endpoint 2 rotation angle `m = g / 2` (corresponding to `ω = -1`). -/
theorem endpoint2_consecutive_k1_D2_unique (g m : ℕ) (hg : 0 < g) (h2g : 2 ∣ g) :
    (0 < m ∧ m < g ∧ g * 2 ∣ m * 4) ↔ m = g / 2 := by
  have hhalf : (g / 2) * 2 = g := Nat.div_mul_cancel h2g
  have hhalf_pos : 0 < g / 2 := by omega
  constructor
  · rintro ⟨hm0, hmlt, hdvd⟩
    have hd : (g / 2) ∣ m :=
      (endpoint2_divisibility_iff g 2 2 m (by decide) (by decide) h2g).mp (by simpa using hdvd)
    rcases hd with ⟨c, rfl⟩
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hcp
      · simp at hm0
      · exact hcp
    have hc_lt : c < 2 := by
      have : (g / 2) * c < (g / 2) * 2 := by rw [hhalf]; exact hmlt
      exact Nat.lt_of_mul_lt_mul_left this
    have hc1 : c = 1 := by omega
    rw [hc1, mul_one]
  · rintro rfl
    refine ⟨hhalf_pos, by omega, ?_⟩
    refine ⟨1, ?_⟩
    calc g / 2 * 4 = ((g / 2) * 2) * 2 := by ring
      _ = g * 2 * 1 := by rw [hhalf]; ring

/-- Anti-fake-closure Laurent Keller witness at `(p₁, p₂) = (2, 1)`, `g = 4, g' = 6`,
`G = 2, D = 2`: `P = 16 x^8 y^4`, `Q = 64 x^12 y^6 + (1/64) x^{-7} y^{-3}` satisfies
the exact Jacobian identity `P_x * Q_y - P_y * Q_x = 1` for all `x ≠ 0, y ≠ 0`. -/
theorem laurent_keller_G2_D2_witness (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let Px := 128 * x ^ 7 * y ^ 4
    let Py := 64 * x ^ 8 * y ^ 3
    let Qx := 768 * x ^ 11 * y ^ 6 - (7 / 64 : ℚ) / (x ^ 8 * y ^ 3)
    let Qy := 384 * x ^ 12 * y ^ 5 - (3 / 64 : ℚ) / (x ^ 7 * y ^ 4)
    Px * Qy - Py * Qx = 1 := by
  dsimp only
  field_simp [hx, hy]
  ring

/-! ## Part II: Case I Regular-Corner Lattice-Step Elimination & Degree Pairs Above 135 -/

/-- Exact Case I direction equation: from `(m + n) * (ρ * a - s * b * l) = l * (ρ - s)`
in `ℤ`, deduce `ρ * ((m + n) * a - l) = s * (l * ((m + n) * b - 1))`. -/
theorem case1_direction_equation (m n a b l ρ s : ℤ)
    (h : (m + n) * (ρ * a - s * b * l) = l * (ρ - s)) :
    ρ * ((m + n) * a - l) = s * (l * ((m + n) * b - 1)) := by
  linarith

/-- Coprime ratio uniqueness: if `ρ * D = s * N` with `Nat.Coprime ρ s` and `D > 0`,
then `ρ = N / Nat.gcd N D`. -/
theorem case1_rho_eq (ρ s N D : ℕ) (hcop : Nat.Coprime ρ s) (hD : 0 < D)
    (heq : ρ * D = s * N) :
    ρ = N / Nat.gcd N D := by
  rcases Nat.eq_zero_or_pos ρ with rfl | hρ_pos
  · have hs1 : s = 1 := by
      have hg : Nat.gcd 0 s = 1 := hcop.gcd_eq_one
      simpa using hg
    rw [hs1, zero_mul, one_mul] at heq
    rw [← heq]
    simp
  · have hdvd_N : ρ ∣ N := hcop.dvd_of_dvd_mul_left ⟨D, heq.symm⟩
    rcases hdvd_N with ⟨k, hk⟩
    have hD_eq : D = s * k := by
      have h1 : ρ * D = ρ * (s * k) := by
        calc ρ * D = s * N := heq
          _ = s * (ρ * k) := by rw [hk]
          _ = ρ * (s * k) := by ring
      exact Nat.eq_of_mul_eq_mul_left hρ_pos h1
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp at hD_eq; omega
      · exact hp
    have hgcd : Nat.gcd N D = k := by
      rw [hk, hD_eq, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
    rw [hgcd, hk, Nat.mul_div_cancel _ hk_pos]

/-- When `δ_b = (m + n) * b - 1` with `m ≥ 2, n ≥ 2, b ≥ 1`, `δ_b` strictly exceeds
both `m * b` and `n * b` (blocking any non-monomial Case I edge in `P` or `Q`). -/
theorem case1_step_exceeds_max_deg (m n b : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hb : 1 ≤ b) :
    m * b < (m + n) * b - 1 ∧ n * b < (m + n) * b - 1 := by
  have hmb : 2 ≤ m * b := by nlinarith
  have hnb : 2 ≤ n * b := by nlinarith
  have hadd : (m + n) * b = m * b + n * b := Nat.add_mul m n b
  omega

/-- Exact `l = 1` GCD reduction: for `S ≥ 1`, `1 ≤ a ≤ b`,
`Nat.gcd (S * b - 1) (S * a - 1) = Nat.gcd (b - a) (S * a - 1)`. -/
theorem case1_l1_gcd_reduction (S a b : ℕ) (hS : 0 < S) (ha : 0 < a) (hab : a ≤ b) :
    Nat.gcd (S * b - 1) (S * a - 1) = Nat.gcd (b - a) (S * a - 1) := by
  have hSa : 1 ≤ S * a := Nat.mul_pos hS ha
  have hsplit : S * b - 1 = (S * a - 1) + S * (b - a) := by
    have h1 : S * b = S * a + S * (b - a) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hab]
    omega
  have hcopS : Nat.Coprime S (S * a - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd S (S * a - 1) ∣ S * a :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left S (S * a - 1)) a
    have hd2 : Nat.gcd S (S * a - 1) ∣ S * a - 1 := Nat.gcd_dvd_right S (S * a - 1)
    have hsub := Nat.dvd_sub hd1 hd2
    have h1 : S * a - (S * a - 1) = 1 := by omega
    rwa [h1] at hsub
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have hd1 : Nat.gcd (S * b - 1) (S * a - 1) ∣ S * b - 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (S * b - 1) (S * a - 1) ∣ S * a - 1 := Nat.gcd_dvd_right _ _
      have hd1' : Nat.gcd (S * b - 1) (S * a - 1) ∣ (S * a - 1) + S * (b - a) := by
        conv at hd1 => rhs; rw [hsplit]
        exact hd1
      have hds : Nat.gcd (S * b - 1) (S * a - 1) ∣ S * (b - a) :=
        (Nat.dvd_add_right hd2).mp hd1'
      have hcop_g : Nat.Coprime (Nat.gcd (S * b - 1) (S * a - 1)) S :=
        (hcopS.symm).coprime_dvd_left hd2
      exact hcop_g.dvd_of_dvd_mul_left hds
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · rw [hsplit]
      exact Nat.dvd_add (Nat.gcd_dvd_right _ _)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) S)
    · exact Nat.gcd_dvd_right _ _

/-- Infinite Family B2a (Divisibility `(b - a) ∣ a`): whenever `b - a` divides `a`,
`gcd((m + n) * b - 1, (m + n) * a - 1) = 1`, so Case I is impossible for all `m, n ≥ 2`. -/
theorem case1_blocked_div_sub (m n a b : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ha : 0 < a) (hab : a ≤ b) (hdiv : (b - a) ∣ a) :
    Nat.gcd ((m + n) * b - 1) ((m + n) * a - 1) = 1 ∧
      m * b < (m + n) * b - 1 ∧ n * b < (m + n) * b - 1 := by
  have hS : 0 < m + n := by omega
  have hgcd : Nat.gcd ((m + n) * b - 1) ((m + n) * a - 1) = 1 := by
    rw [case1_l1_gcd_reduction (m + n) a b hS ha hab]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd (b - a) ((m + n) * a - 1) ∣ (m + n) * a :=
      dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) hdiv) (m + n)
    have hd2 : Nat.gcd (b - a) ((m + n) * a - 1) ∣ (m + n) * a - 1 := Nat.gcd_dvd_right _ _
    have hsub := Nat.dvd_sub hd1 hd2
    have h1 : (m + n) * a - ((m + n) * a - 1) = 1 := by
      have : 1 ≤ (m + n) * a := Nat.mul_pos hS ha
      omega
    rwa [h1] at hsub
  have hb : 1 ≤ b := by omega
  exact ⟨hgcd, case1_step_exceeds_max_deg m n b hm hn hb⟩

/-- Infinite Family (Consecutive Multiplicity `(G k, G (k + 1))`, ALL `G ≥ 1, k ≥ 1`):
Case I is completely eliminated across the entire consecutive multiplicity family. -/
theorem case1_blocked_consecutive_all_G (m n G k : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hG : 0 < G) (hk : 0 < k) :
    let a := G * k
    let b := G * (k + 1)
    Nat.gcd ((m + n) * b - 1) ((m + n) * a - 1) = 1 ∧
      m * b < (m + n) * b - 1 ∧ n * b < (m + n) * b - 1 := by
  have ha : 0 < G * k := Nat.mul_pos hG hk
  have hab : G * k ≤ G * (k + 1) := Nat.mul_le_mul_left G (by omega)
  have hsub : G * (k + 1) - G * k = G := by
    rw [Nat.mul_add, mul_one, Nat.add_sub_cancel_left]
  have hdiv : (G * (k + 1) - G * k) ∣ G * k := by
    rw [hsub]
    exact dvd_mul_right G k
  exact case1_blocked_div_sub m n (G * k) (G * (k + 1)) hm hn ha hab hdiv

/-- Infinite Family B2b (`b = 3 * a` with `2 ∣ (m + n) * a`, covering GGHV corners
`(4,12), (6,18), (7,21), (9,27), (10,30), (11,33), (12,36)` above 135):
`gcd((m + n) * (3 * a) - 1, (m + n) * a - 1) = 1`, eliminating Case I. -/
theorem case1_blocked_ratio3_even (m n a : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ha : 0 < a) (heven : 2 ∣ (m + n) * a) :
    Nat.gcd ((m + n) * (3 * a) - 1) ((m + n) * a - 1) = 1 ∧
      m * (3 * a) < (m + n) * (3 * a) - 1 ∧ n * (3 * a) < (m + n) * (3 * a) - 1 := by
  have hS : 0 < m + n := by omega
  have hSa : 1 ≤ (m + n) * a := Nat.mul_pos hS ha
  have hgcd : Nat.gcd ((m + n) * (3 * a) - 1) ((m + n) * a - 1) = 1 := by
    rw [case1_l1_gcd_reduction (m + n) a (3 * a) hS ha (by omega)]
    have hsub : 3 * a - a = 2 * a := by omega
    rw [hsub]
    have hcop2 : Nat.Coprime 2 ((m + n) * a - 1) := by
      rcases heven with ⟨c, hc⟩
      exact coprime_two_of_mod_two_eq_one ((m + n) * a - 1) (by omega)
    have hcop_a : Nat.Coprime a ((m + n) * a - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hd1 : Nat.gcd a ((m + n) * a - 1) ∣ (m + n) * a :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) (m + n)
      have hd2 : Nat.gcd a ((m + n) * a - 1) ∣ (m + n) * a - 1 := Nat.gcd_dvd_right _ _
      have h1 : (m + n) * a - ((m + n) * a - 1) = 1 := by omega
      have hsub2 := Nat.dvd_sub hd1 hd2
      rwa [h1] at hsub2
    exact (hcop2.mul_left hcop_a).gcd_eq_one
  exact ⟨hgcd, case1_step_exceeds_max_deg m n (3 * a) hm hn (by omega)⟩

/-- Infinite Family B2c (`b = 4 * a` with `(m + n) * a % 3 ≠ 1`, covering GGHV corners
`(6,24), (8,32), (9,36), (10,40)` above 135):
`gcd((m + n) * (4 * a) - 1, (m + n) * a - 1) = 1`, eliminating Case I. -/
theorem case1_blocked_ratio4_mod3 (m n a : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ha : 0 < a) (hmod : ((m + n) * a) % 3 ≠ 1) :
    Nat.gcd ((m + n) * (4 * a) - 1) ((m + n) * a - 1) = 1 ∧
      m * (4 * a) < (m + n) * (4 * a) - 1 ∧ n * (4 * a) < (m + n) * (4 * a) - 1 := by
  have hS : 0 < m + n := by omega
  have hSa : 1 ≤ (m + n) * a := Nat.mul_pos hS ha
  have hgcd : Nat.gcd ((m + n) * (4 * a) - 1) ((m + n) * a - 1) = 1 := by
    rw [case1_l1_gcd_reduction (m + n) a (4 * a) hS ha (by omega)]
    have hsub : 4 * a - a = 3 * a := by omega
    rw [hsub]
    have hcop3 : Nat.Coprime 3 ((m + n) * a - 1) :=
      coprime_three_of_mod_three_ne_zero ((m + n) * a - 1) (by omega)
    have hcop_a : Nat.Coprime a ((m + n) * a - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hd1 : Nat.gcd a ((m + n) * a - 1) ∣ (m + n) * a :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) (m + n)
      have hd2 : Nat.gcd a ((m + n) * a - 1) ∣ (m + n) * a - 1 := Nat.gcd_dvd_right _ _
      have h1 : (m + n) * a - ((m + n) * a - 1) = 1 := by omega
      have hsub2 := Nat.dvd_sub hd1 hd2
      rwa [h1] at hsub2
    exact (hcop3.mul_left hcop_a).gcd_eq_one
  exact ⟨hgcd, case1_step_exceeds_max_deg m n (4 * a) hm hn (by omega)⟩

/-- Infinite Fractional-Chart Family (`l = m + n` and `gcd(l * b - 1, a - 1) = 1`):
the Case I numerator `l * (l * b - 1)` and denominator `l * a - l = l * (a - 1)` have
`gcd = l`, yielding `ρ = l * b - 1`, `gcd(ρ, l) = 1`, and lattice `y`-step
`δ_b = ρ / gcd(ρ, l) = (m + n) * b - 1 > max(m, n) * b`. -/
theorem case1_blocked_fractional_l_eq_sum (m n a b : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hb : 1 ≤ b)
    (hcop : Nat.Coprime ((m + n) * b - 1) (a - 1)) :
    let l := m + n
    let N := l * (l * b - 1)
    let D := l * a - l
    let ρ := N / Nat.gcd N D
    let δ_b := ρ / Nat.gcd ρ l
    ρ = l * b - 1 ∧ δ_b = l * b - 1 ∧ m * b < δ_b ∧ n * b < δ_b := by
  have hl : 0 < m + n := by omega
  have hD_eq : (m + n) * a - (m + n) = (m + n) * (a - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hgcd : Nat.gcd ((m + n) * ((m + n) * b - 1)) ((m + n) * a - (m + n)) = m + n := by
    rw [hD_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hρ : ((m + n) * ((m + n) * b - 1)) /
      Nat.gcd ((m + n) * ((m + n) * b - 1)) ((m + n) * a - (m + n)) = (m + n) * b - 1 := by
    rw [hgcd, Nat.mul_div_cancel_left _ hl]
  have hcop_l : Nat.Coprime ((m + n) * b - 1) (m + n) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd ((m + n) * b - 1) (m + n) ∣ (m + n) * b :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) b
    have hd2 : Nat.gcd ((m + n) * b - 1) (m + n) ∣ (m + n) * b - 1 := Nat.gcd_dvd_left _ _
    have h1 : (m + n) * b - ((m + n) * b - 1) = 1 := by
      have : 1 ≤ (m + n) * b := Nat.mul_pos hl hb
      omega
    have hsub := Nat.dvd_sub hd1 hd2
    rwa [h1] at hsub
  have hδ : ((m + n) * b - 1) / Nat.gcd ((m + n) * b - 1) (m + n) = (m + n) * b - 1 := by
    rw [hcop_l.gcd_eq_one, Nat.div_one]
  have hbound := case1_step_exceeds_max_deg m n b hm hn hb
  dsimp only
  rw [hρ, hδ]
  exact ⟨rfl, rfl, hbound.1, hbound.2⟩

/-- Concrete Degree-150 Open Chain Corollary: `(10, 40) → (16/5, 6)` has Case I
eliminated for both `(3, 2)` and `(2, 3)` (`ρ = 29, δ_b = 29 > 18`). -/
theorem deg150_open_chain_16_5_6_case1_blocked :
    let N := 5 * (5 * 6 - 1)
    let D := 5 * 16 - 5
    let ρ := N / Nat.gcd N D
    let δ_b := ρ / Nat.gcd ρ 5
    ρ = 29 ∧ δ_b = 29 ∧ 3 * 6 < δ_b ∧ 2 * 6 < δ_b := by
  exact case1_blocked_fractional_l_eq_sum 3 2 16 6
    (by decide) (by decide) (by decide) (by decide)

/-- Concrete Degree-150 Chain Corollary: `(10, 40) → (18/5, 8)` has Case I
eliminated for both `(3, 2)` and `(2, 3)` (`ρ = 39, δ_b = 39 > 24`). -/
theorem deg150_chain_18_5_8_case1_blocked :
    let N := 5 * (5 * 8 - 1)
    let D := 5 * 18 - 5
    let ρ := N / Nat.gcd N D
    let δ_b := ρ / Nat.gcd ρ 5
    ρ = 39 ∧ δ_b = 39 ∧ 3 * 8 < δ_b ∧ 2 * 8 < δ_b := by
  exact case1_blocked_fractional_l_eq_sum 3 2 18 8
    (by decide) (by decide) (by decide) (by decide)

/-- Concrete Degree-144 & Degree-140 Frontier Corollaries:
Case I is eliminated on `(12, 36)` at `(2, 3)` (deg `(96, 144)`),
`(6, 18)` at `(5, 6)` (deg `(120, 144)`), `(7, 21)` at `(3, 5)` (deg `(84, 140)`, `F_9`),
and `(10, 40)` at `(2, 3)` (deg `(100, 150)`). -/
theorem beyond135_concrete_case1_eliminations :
    (Nat.gcd (5 * 36 - 1) (5 * 12 - 1) = 1 ∧ 3 * 36 < 5 * 36 - 1) ∧
    (Nat.gcd (11 * 18 - 1) (11 * 6 - 1) = 1 ∧ 6 * 18 < 11 * 18 - 1) ∧
    (Nat.gcd (8 * 21 - 1) (8 * 7 - 1) = 1 ∧ 5 * 21 < 8 * 21 - 1) ∧
    (Nat.gcd (5 * 40 - 1) (5 * 10 - 1) = 1 ∧ 3 * 40 < 5 * 40 - 1) := by
  have h1 := case1_blocked_ratio3_even 2 3 12 (by decide) (by decide) (by decide) (by decide)
  have h2 := case1_blocked_ratio3_even 5 6 6 (by decide) (by decide) (by decide) (by decide)
  have h3 := case1_blocked_ratio3_even 3 5 7 (by decide) (by decide) (by decide) (by decide)
  have h4 := case1_blocked_ratio4_mod3 2 3 10 (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨h1.1, h1.2.2⟩, ⟨h2.1, h2.2.2⟩, ⟨h3.1, h3.2.2⟩, ⟨h4.1, h4.2.2⟩⟩

#print axioms reg_prefix_index_iff
#print axioms horiz_prefix_index_iff
#print axioms prefix_index_range_eq
#print axioms chart_bridge_coeff_eq
#print axioms divisor_lock_N
#print axioms consecutive_divisor_lock
#print axioms consecutive_parity_lock
#print axioms consecutive_G2_dichotomy
#print axioms consecutive_odd_G_horizontal_iff
#print axioms endpoint2_divisibility_iff
#print axioms endpoint2_exact_count
#print axioms endpoint2_consecutive_k1_D1_empty
#print axioms endpoint2_consecutive_k1_D2_unique
#print axioms laurent_keller_G2_D2_witness
#print axioms case1_direction_equation
#print axioms case1_rho_eq
#print axioms case1_step_exceeds_max_deg
#print axioms case1_l1_gcd_reduction
#print axioms case1_blocked_div_sub
#print axioms case1_blocked_consecutive_all_G
#print axioms case1_blocked_ratio3_even
#print axioms case1_blocked_ratio4_mod3
#print axioms case1_blocked_fractional_l_eq_sum
#print axioms deg150_open_chain_16_5_6_case1_blocked
#print axioms deg150_chain_18_5_8_case1_blocked
#print axioms beyond135_concrete_case1_eliminations

end JC2.ConsecutiveBridgeBeyond135
